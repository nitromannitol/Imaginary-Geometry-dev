import IGBlueprint.Lib.N24_5RayCore
import QuantumZipper.Proofs.Complex.TopoJaniszewski

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N27_3

/-- In a half disc with a crosscut from the circle to the centre, a point near the centre below the
real axis is joined to the diameter on one side of the centre, off the crosscut and off any compact
set that stays away from the diameter and meets the crosscut only on the circle. -/
theorem halfDisc_shore {r : ℝ} (hr : 0 < r) {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (hinj : InjOn β (Icc 0 1)) (h0 : ‖β 0‖ = r) (hlt : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖β τ‖ < r)
    (h1 : β 1 = 0) (him : ∀ τ ∈ Ioo (0 : ℝ) 1, (β τ).im ≠ 0)
    {E : Set ℂ} (hE : IsCompact E) (hEr : ∀ x : ℝ, |x| ≤ r → (x : ℂ) ∉ E)
    (hEβ : ∀ w ∈ E, w ∈ β '' Icc 0 1 → ‖w‖ = r)
    {c c' : ℝ} (hc : c ∈ Ioo 0 r) (hc' : c' ∈ Ioo (-r) 0) :
    ∃ δ > (0 : ℝ), ∀ z : ℂ, ‖z‖ < δ → z.im < 0 → z ∉ β '' Icc 0 1 →
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ P : Set ℂ, IsPreconnected P ∧
        P ⊆ {w : ℂ | ‖w‖ < r ∧ w.im < 0} \ (β '' Icc 0 1 ∪ E) ∧ z ∈ P ∧
        ((c : ℂ) - η * I ∈ P ∨ (c' : ℂ) - η * I ∈ P) := by
  set Ω : Set ℂ := {w : ℂ | ‖w‖ < r ∧ w.im < 0} with hΩ
  set K : Set ℂ := β '' Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hβ
  have h0K : (0 : ℂ) ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_im continuous_const)
  have hΩcv : Convex ℝ Ω := by
    have : Ω = ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0} := by ext w; simp [hΩ, mem_ball_zero_iff]
    rw [this]
    exact (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
  -- points of the diameter other than the centre are off the crosscut
  have hreal : ∀ x : ℝ, |x| < r → x ≠ 0 → (x : ℂ) ∉ K := by
    rintro x hx hx0 ⟨τ, hτ, hτx⟩
    have hτ0 : τ ≠ 0 := by
      intro h
      rw [h] at hτx
      rw [hτx, norm_real, Real.norm_eq_abs] at h0
      exact hx.ne h0
    have hτ1 : τ ≠ 1 := by
      intro h
      rw [h, h1] at hτx
      exact hx0 (ofReal_eq_zero.1 hτx.symm)
    exact him τ ⟨hτ.1.lt_of_ne hτ0.symm, hτ.2.lt_of_ne hτ1⟩ (by rw [hτx, ofReal_im])
  -- the lower semicircle and the boundary of the half disc
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {w : ℂ | w.im ≤ 0} with hS
  set D : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-r) r with hD
  have hSc : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_le continuous_im
    continuous_const)
  have hDc : IsCompact D := isCompact_Icc.image continuous_ofReal
  -- the semicircle does not separate
  set a : ℝ → ℂ := fun τ => r * Complex.exp ((Real.pi + Real.pi * τ : ℝ) * I) with ha
  have haim : ∀ τ : ℝ, (a τ).im = r * Real.sin (Real.pi + Real.pi * τ) := by
    intro τ
    simp only [ha, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hanorm : ∀ τ : ℝ, ‖a τ‖ = r := by
    intro τ
    simp only [ha, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have haS : a '' Icc 0 1 = S := by
    apply Subset.antisymm
    · rintro w ⟨τ, hτ, rfl⟩
      refine ⟨by rw [mem_sphere_zero_iff_norm, hanorm], ?_⟩
      show (a τ).im ≤ 0
      rw [haim, add_comm, Real.sin_add_pi]
      have : 0 ≤ Real.sin (Real.pi * τ) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hτ.1) (by nlinarith [Real.pi_pos, hτ.2])
      nlinarith
    · rintro w ⟨hw, hwim⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have hwim' : (-w).im ≥ 0 := by
        rw [neg_im]
        have : w.im ≤ 0 := hwim
        linarith
      have h01 : 0 ≤ arg (-w) := arg_nonneg_iff.2 hwim'
      refine ⟨arg (-w) / Real.pi, ⟨div_nonneg h01 Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩, ?_⟩
      have hpi : Real.pi * (arg (-w) / Real.pi) = arg (-w) := by field_simp
      have hw' := norm_mul_exp_arg_mul_I (-w)
      rw [norm_neg, hw] at hw'
      simp only [ha, hpi]
      push_cast
      rw [add_mul, Complex.exp_add, exp_pi_mul_I]
      linear_combination (-1 : ℂ) * hw'
  have hacont : Continuous a := by
    simp only [ha]
    fun_prop
  have hainj : InjOn a (Icc 0 1) := by
    intro s hs t ht h
    simp only [ha] at h
    have h' := mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    have h2 : Real.pi * s = Real.pi * t + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have h3 : s = t + 2 * n := by
      have : Real.pi * s = Real.pi * (t + 2 * n) := by rw [h2]; ring
      exact mul_left_cancel₀ Real.pi_pos.ne' this
    have hn0 : n = 0 := by
      have l : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
      have u : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
      have l' : (-1 : ℤ) < n := by exact_mod_cast l
      have u' : n < (1 : ℤ) := by exact_mod_cast u
      omega
    rw [h3, hn0]
    simp
  -- a far point
  set Z : ℂ := -(2 * r : ℝ) * I with hZ
  have hZn : ‖Z‖ = 2 * r := by
    rw [hZ, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  -- step one: reach the diameter off the crosscut
  have key : ∀ z ∈ Ω, z ∉ K → ∃ x : ℝ, |x| < r ∧ x ≠ 0 ∧
      (x : ℂ) ∈ closure (connectedComponentIn (Ω \ K) z) := by
    intro z hzΩ hzK
    by_contra hcon
    push Not at hcon
    have hzS : z ∉ S := fun h => by
      have := mem_sphere_zero_iff_norm.1 h.1
      exact hzΩ.1.ne this
    have hZS : Z ∉ S := fun h => by
      have := mem_sphere_zero_iff_norm.1 h.1
      rw [hZn] at this; linarith
    have hZK : Z ∉ K := by
      rintro ⟨τ, hτ, hτZ⟩
      have : ‖β τ‖ ≤ r := by
        rcases hτ.1.eq_or_lt with h | h
        · rw [← h, h0]
        · exact (hlt τ ⟨h, hτ.2⟩).le
      rw [hτZ, hZn] at this; linarith
    have hA : Z ∈ connectedComponentIn Sᶜ z := by
      rw [← haS]
      exact N24_5Ray.mem_cc_of_arc hacont.continuousOn hainj (haS ▸ hzS) (haS ▸ hZS)
    have hB : Z ∈ connectedComponentIn Kᶜ z := N24_5Ray.mem_cc_of_arc hβ hinj hzK hZK
    have hAB : IsPreconnected (S ∩ K) := by
      refine (subsingleton_singleton (a := β 0)).anti ?_ |>.isPreconnected
      rintro w ⟨hwS, τ, hτ, rfl⟩
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h]; rfl
      · have := mem_sphere_zero_iff_norm.1 hwS.1
        exact absurd this (hlt τ ⟨h, hτ.2⟩).ne
    have hJ := QuantumZipper.CA.Topo.janiszewski hSc hKc hAB (by simp [hzS, hzK])
      (by simp [hZS, hZK]) hA hB
    set P0 := connectedComponentIn (S ∪ K)ᶜ z with hP0
    set C := connectedComponentIn (Ω \ K) z with hC
    have hzP0 : z ∈ P0 := mem_connectedComponentIn (by simp [hzS, hzK])
    have hzC : z ∈ C := mem_connectedComponentIn ⟨hzΩ, hzK⟩
    have hCo : IsOpen C := (hΩo.sdiff hKc.isClosed).connectedComponentIn
    have hsub : P0 ⊆ C := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hCo ⟨z, hzP0, hzC⟩ ?_
      rintro p ⟨hpC, hpP⟩
      have hpSK : p ∉ S ∪ K := connectedComponentIn_subset _ _ hpP
      have hpcl : p ∈ closure Ω := closure_mono
        ((connectedComponentIn_subset _ _).trans diff_subset) hpC
      have hple : ‖p‖ ≤ r ∧ p.im ≤ 0 := by
        have : closure Ω ⊆ {w : ℂ | ‖w‖ ≤ r ∧ w.im ≤ 0} :=
          closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
            ((isClosed_le continuous_norm continuous_const).inter
              (isClosed_le continuous_im continuous_const))
        exact this hpcl
      have hpr : ‖p‖ < r := hple.1.lt_of_ne fun h =>
        hpSK (Or.inl ⟨mem_sphere_zero_iff_norm.2 h, hple.2⟩)
      have hpim : p.im < 0 := by
        refine hple.2.lt_of_ne fun h => ?_
        have hpx : p = (p.re : ℂ) := Complex.ext rfl (by simp [h])
        have hp0 : p.re ≠ 0 := by
          intro h'
          exact hpSK (Or.inr (by rw [hpx, h', ofReal_zero]; exact h0K))
        have habs : |p.re| < r := (abs_re_le_norm p).trans_lt hpr
        exact hcon p.re habs hp0 (hpx ▸ hpC)
      have hpΩ : p ∈ Ω \ K := ⟨⟨hpr, hpim⟩, fun h => hpSK (Or.inr h)⟩
      -- a point of the closure of a component lying in the open set lies in the component
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hΩo.sdiff hKc.isClosed) p hpΩ
      obtain ⟨q, hqC, hqd⟩ := Metric.mem_closure_iff.1 hpC ρ hρ
      have hqball : q ∈ ball p ρ := by rwa [mem_ball, dist_comm]
      have : ball p ρ ⊆ connectedComponentIn (Ω \ K) q :=
        (convex_ball p ρ).isPreconnected.subset_connectedComponentIn hqball hball
      rw [← connectedComponentIn_eq hqC] at this
      exact this (mem_ball_self hρ)
    have : Z ∈ Ω \ K := connectedComponentIn_subset _ _ (hsub hJ)
    have := this.1.1
    rw [hZn] at this; linarith
  -- the compact set stays away from the diameter
  have hDE : Disjoint D E := by
    rw [disjoint_left]
    rintro w ⟨x, hx, rfl⟩ hwE
    exact hEr x (abs_le.2 ⟨hx.1, hx.2⟩) hwE
  obtain ⟨δ0, hδ0, hthick⟩ := hDE.exists_thickenings hDc hE.isClosed
  refine ⟨min δ0 r, lt_min hδ0 hr, fun z hz hzim hzK => ?_⟩
  have hzr : ‖z‖ < r := hz.trans_le (min_le_right _ _)
  have hzΩ : z ∈ Ω := ⟨hzr, hzim⟩
  -- the strip below the diameter misses the compact set
  set T : Set ℂ := Ω ∩ {w : ℂ | -δ0 < w.im} with hT
  have hTcv : Convex ℝ T := hΩcv.inter (convex_halfSpace_im_gt (-δ0))
  have hTE : ∀ w ∈ T, w ∉ E := by
    intro w hw hwE
    have h1' : w ∈ thickening δ0 D := by
      rw [mem_thickening_iff]
      refine ⟨(w.re : ℂ), ⟨w.re, ?_, rfl⟩, ?_⟩
      · have := abs_le.1 ((abs_re_le_norm w).trans hw.1.1.le)
        exact ⟨this.1, this.2⟩
      · rw [dist_eq_norm]
        have : w - (w.re : ℂ) = (w.im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_neg hw.1.2]
        linarith [show -δ0 < w.im from hw.2]
    exact disjoint_left.1 hthick h1' (self_subset_thickening hδ0 E hwE)
  have hzT : z ∈ T := by
    refine ⟨hzΩ, ?_⟩
    have := (abs_im_le_norm z).trans_lt (hz.trans_le (min_le_left _ _))
    exact (abs_lt.1 this).1
  obtain ⟨x, hxr, hx0, hxC⟩ := key z hzΩ hzK
  -- the shore on the side of `x`
  obtain ⟨e, he0, her, hex, hsame⟩ : ∃ e : ℝ, e ≠ 0 ∧ |e| < r ∧ (e = c ∨ e = c') ∧
      ∀ y ∈ uIcc x e, |y| < r ∧ y ≠ 0 := by
    have hxr' := abs_lt.1 hxr
    rcases lt_or_gt_of_ne hx0 with h | h
    · refine ⟨c', hc'.2.ne, abs_lt.2 ⟨hc'.1, hc'.2.trans hr⟩, Or.inr rfl, fun y hy => ?_⟩
      have hy1 : min x c' ≤ y := hy.1
      have hy2 : y ≤ max x c' := hy.2
      have l : -r < y := (lt_min hxr'.1 hc'.1).trans_le hy1
      have u : y < 0 := hy2.trans_lt (max_lt h hc'.2)
      exact ⟨abs_lt.2 ⟨l, u.trans hr⟩, u.ne⟩
    · refine ⟨c, hc.1.ne', abs_lt.2 ⟨by linarith [hc.1], hc.2⟩, Or.inl rfl, fun y hy => ?_⟩
      have hy1 : min x c ≤ y := hy.1
      have hy2 : y ≤ max x c := hy.2
      have l : 0 < y := (lt_min h hc.1).trans_le hy1
      have u : y < r := hy2.trans_lt (max_lt hxr'.2 hc.2)
      exact ⟨abs_lt.2 ⟨by linarith, u⟩, l.ne'⟩
  -- the segment of the diameter is away from the crosscut
  set G : Set ℂ := (fun y : ℝ => (y : ℂ)) '' uIcc x e with hG
  have hGc : IsCompact G := isCompact_uIcc.image continuous_ofReal
  have hGK : Disjoint G K := by
    rw [disjoint_left]
    rintro w ⟨y, hy, rfl⟩
    exact hreal y (hsame y hy).1 (hsame y hy).2
  obtain ⟨ρ, hρ, hGthick⟩ := hGK.exists_thickenings hGc hKc.isClosed
  set ρ' := min ρ (r - max |x| |e|) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (sub_pos.2 (max_lt hxr her))
  -- a point of the component near `x`
  obtain ⟨q, hqC, hqd⟩ := Metric.mem_closure_iff.1 hxC ρ' hρ'0
  have hqΩ : q ∈ Ω \ K := connectedComponentIn_subset _ _ hqC
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < ρ' ∧ η < δ0 ∧ η < r - |e| := by
    have h0' : (0 : ℝ) < min ρ' (min δ0 (r - |e|)) :=
      lt_min hρ'0 (lt_min hδ0 (sub_pos.2 her))
    filter_upwards [Ioo_mem_nhdsGT h0'] with η hη
    exact ⟨hη.1, hη.2.trans_le (min_le_left _ _),
      hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  filter_upwards [hsmall] with η ⟨hη0, hηρ, hηδ, hηr⟩
  -- the strip along the segment
  set W : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) - p.2 * I) '' (uIcc x e ×ˢ {η}) with hW
  have hWc : IsPreconnected W :=
    (isPreconnected_uIcc.prod isPreconnected_singleton).image _ (by fun_prop)
  have hηnorm : ∀ y : ℝ, ‖(y : ℂ) - η * I‖ ≤ |y| + η := by
    intro y
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hη0]
  have hηim : ∀ y : ℝ, ((y : ℂ) - η * I).im = -η := by intro y; simp
  have hWΩ : W ⊆ Ω \ K := by
    rintro w ⟨⟨y, η'⟩, ⟨hy, hη'⟩, rfl⟩
    have hη'' : η' = η := hη'
    subst η'
    change y ∈ uIcc x e at hy
    refine ⟨⟨?_, by simpa only [hηim] using neg_lt_zero.2 hη0⟩, fun hK' => ?_⟩
    · have hym : |y| ≤ max |x| |e| := by
        have h1' : min x e ≤ y := hy.1
        have h2' : y ≤ max x e := hy.2
        refine abs_le.2 ⟨?_, h2'.trans (max_le_max (le_abs_self x) (le_abs_self e))⟩
        refine le_trans (le_min ?_ ?_) h1'
        · exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le x)
        · exact (neg_le_neg (le_max_right _ _)).trans (neg_abs_le e)
      have := min_le_right ρ (r - max |x| |e|)
      exact (hηnorm y).trans_lt (by linarith)
    · refine disjoint_left.1 hGthick ?_ (self_subset_thickening hρ K hK')
      rw [mem_thickening_iff]
      refine ⟨(y : ℂ), ⟨y, hy, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have : (y : ℂ) - η * I - y = -(η * I) := by ring
      rw [this, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hη0]
      exact hηρ.trans_le (min_le_left _ _)
  -- the half ball at `x`
  set H : Set ℂ := ball (x : ℂ) ρ' ∩ {w : ℂ | w.im < 0} with hH
  have hHc : IsPreconnected H := ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hHΩ : H ⊆ Ω \ K := by
    rintro w ⟨hwb, hwim⟩
    rw [mem_ball, dist_eq_norm] at hwb
    refine ⟨⟨?_, hwim⟩, fun hK' => ?_⟩
    · have h1' := norm_le_insert' w (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at h1'
      have := min_le_right ρ (r - max |x| |e|)
      have := le_max_left |x| |e|
      linarith
    · refine disjoint_left.1 hGthick ?_ (self_subset_thickening hρ K hK')
      rw [mem_thickening_iff]
      refine ⟨(x : ℂ), ⟨x, left_mem_uIcc, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      exact hwb.trans_le (min_le_left _ _)
  have hqH : q ∈ H := ⟨by rwa [mem_ball, dist_comm], hqΩ.1.2⟩
  have hxH : (x : ℂ) - η * I ∈ H := by
    refine ⟨?_, by simpa only [mem_setOf_eq, hηim] using neg_lt_zero.2 hη0⟩
    rw [mem_ball, dist_eq_norm]
    have : (x : ℂ) - η * I - x = -(η * I) := by ring
    rw [this, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hη0]
    exact hηρ
  have hxW : (x : ℂ) - η * I ∈ W := ⟨(x, η), ⟨left_mem_uIcc, rfl⟩, rfl⟩
  have heW : (e : ℂ) - η * I ∈ W := ⟨(e, η), ⟨right_mem_uIcc, rfl⟩, rfl⟩
  set P := connectedComponentIn (Ω \ K) z with hP
  have hqP : connectedComponentIn (Ω \ K) q = P := (connectedComponentIn_eq hqC).symm
  have hHP : H ⊆ P := hqP ▸ hHc.subset_connectedComponentIn hqH hHΩ
  have hWP : W ⊆ P := by
    have h1' : (x : ℂ) - η * I ∈ P := hHP hxH
    rw [hP, connectedComponentIn_eq h1']
    exact hWc.subset_connectedComponentIn hxW hWΩ
  have heP : (e : ℂ) - η * I ∈ P := hWP heW
  have hzP : z ∈ P := mem_connectedComponentIn ⟨hzΩ, hzK⟩
  have heT : (e : ℂ) - η * I ∈ T := by
    refine ⟨(hWΩ heW).1, ?_⟩
    show -δ0 < ((e : ℂ) - η * I).im
    rw [hηim]; linarith
  -- avoiding the compact set as well
  set J : Set ℂ := S ∪ D with hJ
  set Hb : Set ℂ := {w : ℂ | ‖w‖ ≤ r ∧ w.im ≤ 0} with hHb
  have hHbc : IsCompact Hb := by
    have : Hb = closedBall (0 : ℂ) r ∩ {w : ℂ | w.im ≤ 0} := by
      ext w; simp [hHb, mem_closedBall_zero_iff]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_im continuous_const)
  have hJc : IsCompact J := hSc.union hDc
  have hΩJ : ∀ w ∈ Ω, w ∉ J := by
    rintro w hw (h | ⟨y, -, rfl⟩)
    · exact hw.1.ne (mem_sphere_zero_iff_norm.1 h.1)
    · simpa using hw.2
  have hJpre : IsPreconnected J := by
    have hSpre : IsPreconnected S := haS ▸ isPreconnected_Icc.image a hacont.continuousOn
    have hDpre : IsPreconnected D := isPreconnected_Icc.image _ continuous_ofReal.continuousOn
    refine hSpre.union (r : ℂ) ⟨?_, by simp⟩ ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩ hDpre
    rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  set A : Set ℂ := J ∪ (K ∩ Hb) with hAdef
  set B : Set ℂ := J ∪ (E ∩ Hb) with hBdef
  have hAc : IsCompact A := hJc.union (hKc.inter_right hHbc.isClosed)
  have hBc : IsCompact B := hJc.union (hE.inter_right hHbc.isClosed)
  have hABJ : A ∩ B = J := by
    refine Subset.antisymm ?_ (subset_inter subset_union_left subset_union_left)
    rintro w ⟨hwA | ⟨hwK, hwb⟩, hwB⟩
    · exact hwA
    rcases hwB with hwB | ⟨hwE, -⟩
    · exact hwB
    exact Or.inl ⟨mem_sphere_zero_iff_norm.2 (hEβ w hwE hwK), hwb.2⟩
  have hnot : ∀ w ∈ Ω, w ∉ K → w ∉ E → w ∉ A ∪ B := by
    rintro w hw hwK hwE ((h | h) | (h | h))
    exacts [hΩJ w hw h, hwK h.1, hΩJ w hw h, hwE h.1]
  have heK : (e : ℂ) - η * I ∉ K := (hWΩ heW).2
  have heE := hTE _ heT
  have heA : (e : ℂ) - η * I ∈ connectedComponentIn Aᶜ z := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hzP ?_ heP
    intro w hw
    have hw' := connectedComponentIn_subset _ _ hw
    rintro (h | h)
    exacts [hΩJ w hw'.1 h, hw'.2 h.1]
  have heB : (e : ℂ) - η * I ∈ connectedComponentIn Bᶜ z := by
    refine hTcv.isPreconnected.subset_connectedComponentIn hzT ?_ heT
    intro w hw
    rintro (h | h)
    exacts [hΩJ w hw.1 h, hTE w hw h.1]
  have hfin := QuantumZipper.CA.Topo.janiszewski hAc hBc (hABJ ▸ hJpre)
    (hnot z hzΩ hzK (hTE z hzT)) (hnot _ (hWΩ heW).1 heK heE) heA heB
  set Q := connectedComponentIn (A ∪ B)ᶜ z with hQ
  have hzQ : z ∈ Q := mem_connectedComponentIn (hnot z hzΩ hzK (hTE z hzT))
  -- the component cannot leave the half disc
  have hQΩ : Q ⊆ Ω := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hΩo
      ⟨z, hzQ, hzΩ⟩ ?_
    rintro p ⟨hpc, hpQ⟩
    have hpAB := connectedComponentIn_subset _ _ hpQ
    have hple : p ∈ Hb := closure_minimal
      (show Ω ⊆ Hb from fun w hw => ⟨hw.1.le, hw.2.le⟩) hHbc.isClosed hpc
    have hpJ : p ∉ J := fun h => hpAB (Or.inl (Or.inl h))
    refine ⟨hple.1.lt_of_ne fun h => hpJ (Or.inl ⟨mem_sphere_zero_iff_norm.2 h, hple.2⟩),
      hple.2.lt_of_ne fun h => hpJ (Or.inr ⟨p.re, ?_, Complex.ext rfl (by simp [h])⟩)⟩
    have := abs_le.1 ((abs_re_le_norm p).trans hple.1)
    exact ⟨this.1, this.2⟩
  refine ⟨Q, isPreconnected_connectedComponentIn, fun w hw => ?_, hzQ, ?_⟩
  · have hwAB := connectedComponentIn_subset _ _ hw
    have hwΩ := hQΩ hw
    have hwb : w ∈ Hb := ⟨hwΩ.1.le, hwΩ.2.le⟩
    refine ⟨hwΩ, ?_⟩
    rintro (h | h)
    exacts [hwAB (Or.inl (Or.inr ⟨h, hwb⟩)), hwAB (Or.inr (Or.inr ⟨h, hwb⟩))]
  · rcases hex with rfl | rfl
    · exact Or.inl hfin
    · exact Or.inr hfin

end IGBlueprint.Lib.N27_3
