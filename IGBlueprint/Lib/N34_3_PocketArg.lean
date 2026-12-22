import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N27_4_DiskAtlas

/-! Node 34.3: the argument of the pocket map. Two lenses with a common calibrated left wall
differ by a map of the half plane, and the difference of their lifted arguments is the lifted
argument of that map which vanishes on the negative reals. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

private lemma eq_of_cos_one {D : ℝ → ℝ} (hc : ContinuousOn D (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, Real.cos (D t) = 1) (h1 : D 1 = 0) : D 0 = 0 := by
  by_contra h0
  have h0' : Real.cos (D 0) = 1 := h 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h0'
  have hn0 : n ≠ 0 := by
    intro e
    apply h0
    rw [← hn, e]
    simp
  have hπ := Real.pi_pos
  have hbig : π ≤ |D 0| := by
    have h1n : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [← hn, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
    nlinarith
  have hmid : ∃ t ∈ Icc (0:ℝ) 1, D t = π ∨ D t = -π := by
    rcases le_abs.1 hbig with hb | hb
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hc
        (show π ∈ Icc (D 1) (D 0) from ⟨by rw [h1]; exact hπ.le, hb⟩)
      exact ⟨t, ht, Or.inl e⟩
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc
        (show -π ∈ Icc (D 0) (D 1) from ⟨by linarith, by rw [h1]; linarith⟩)
      exact ⟨t, ht, Or.inr e⟩
  obtain ⟨t, ht, e | e⟩ := hmid
  · have := h t ht
    rw [e, Real.cos_pi] at this
    norm_num at this
  · have := h t ht
    rw [e, Real.cos_neg, Real.cos_pi] at this
    norm_num at this

private lemma argOf_div {a b : ℝ} {u v : ℂ} (hu : ArgOf a u) (hv : ArgOf b v) :
    cis (a - b) = (u / v) / (‖u / v‖ : ℂ) := by
  have h1 : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * cis (a - b) := by
    have e : cis (a - b) = cis a / cis b := by
      unfold cis
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [e]
    conv_lhs => rw [hu.2, hv.2]
    push_cast
    ring
  have h2 : ‖u / v‖ = ‖u‖ / ‖v‖ := norm_div u v
  have h3 : ((‖u‖ / ‖v‖ : ℝ) : ℂ) ≠ 0 := by
    have := norm_pos_iff.2 hu.1
    have := norm_pos_iff.2 hv.1
    exact_mod_cast (show ‖u‖ / ‖v‖ ≠ 0 by positivity)
  rw [h2]
  conv_rhs => rw [h1]
  rw [mul_div_cancel_left₀ _ h3]

/-- The difference of the arguments of two lenses with a common calibrated left wall is the
lifted argument of the map between them, and it vanishes on the negative reals. -/
theorem pocket_arg {a : Passage} (haI : a.I = univ) (f m : Lens) (hfv : f.valid) (hmv : m.valid)
    (hfa : f.agrees a .left) (hma : m.agrees a .left)
    (hmb : packed '' range a.pos = bank m.chart .left)
    (g : ℂ → ℂ) (hgc : ContinuousOn g (closure H \ {0}))
    (hgm : MapsTo g (closure H \ {0}) (closure H \ {0}))
    (hgi : InjOn g (closure H \ {0})) (hgd : DifferentiableOn ℂ g H) (hgH : MapsTo g H H)
    (hfg : ∀ z ∈ closure H \ {0}, f.chart (pt (g z)) = m.chart (pt z))
    (hneg : ∀ x : ℝ, x < 0 → (g x).im = 0 ∧ (g x).re < 0) :
    Lift H g (fun u => m.argument u - f.argument (g u)) ∧
      ∀ x ∈ Side.left.ray, Tendsto (fun u => m.argument u - f.argument (g u))
        (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hopen : IsOpen H := QuantumZipper.isOpen_H
  have hsub : H ⊆ closure H \ {0} := fun z hz =>
    N29_8.mem_base (le_of_lt hz) (N29_8.ne_zero_of_im hz)
  have hlift : ∀ z ∈ closure H \ {0}, f.liftMap (g z) = m.liftMap z := fun z hz => by
    change unpack (f.chart (pt (g z))) = unpack (m.chart (pt z))
    rw [hfg z hz]
  -- the turns differ by an argument of the divided difference of `g`
  have hcis : ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w →
      cis (m.turn z w - f.turn (g z) (g w)) =
        ((g w - g z)/(w - z)) / (‖(g w - g z)/(w - z)‖ : ℂ) := by
    intro z hz w hw hne
    have hne' : g z ≠ g w := fun e => hne (hgi hz hw e)
    have h1 := (hmv.2.2.2.2.2 z hz w hw hne).1
    have h2 := (hfv.2.2.2.2.2 _ (hgm hz) _ (hgm hw) hne').1
    rw [hlift z hz, hlift w hw] at h2
    have hgne : g w - g z ≠ 0 := sub_ne_zero.2 hne'.symm
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
    have hm0 : m.liftMap w - m.liftMap z ≠ 0 := (div_ne_zero_iff.1 h1.1).1
    have e : (m.liftMap w - m.liftMap z)/(w - z) / ((m.liftMap w - m.liftMap z)/(g w - g z)) =
        (g w - g z)/(w - z) := by field_simp
    rw [← e]
    exact argOf_div h1 h2
  -- the argument of `g` is the limit of this difference
  have htend : ∀ z ∈ H, Tendsto (fun w => m.turn z w - f.turn (g z) (g w)) (𝓝[≠] z)
      (𝓝 (m.argument z - f.argument (g z))) := by
    intro z hz
    refine (N29_8.tendsto_turn hmv hz).sub ((N29_8.tendsto_turn hfv (hgH hz)).comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((hgd z hz).differentiableAt (hopen.mem_nhds hz)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz)]
        with w hw hwH
      exact fun e => hw (hgi (hsub hwH) (hsub hz) e)
  have hslope : ∀ z ∈ H, Tendsto (fun w => (g w - g z)/(w - z)) (𝓝[≠] z) (𝓝 (deriv g z)) := by
    intro z hz
    refine (((hgd z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt.tendsto_slope).congr
      fun w => ?_
    rw [slope_def_field]
  have hcisc : Continuous cis := by
    unfold cis
    fun_prop
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (N29_8.continuousOn_argument hmv).sub
      ((N29_8.continuousOn_argument hfv).comp hgd.continuousOn hgH)
  · intro z hz
    have hd0 : deriv g z ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hopen hgd (hgi.mono hsub) hz
    have hn0 : (‖deriv g z‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.2 hd0)
    have h1 := (hcisc.tendsto _).comp (htend z hz)
    have h2 : Tendsto (fun w => ((g w - g z)/(w - z)) / (‖(g w - g z)/(w - z)‖ : ℂ)) (𝓝[≠] z)
        (𝓝 (deriv g z / (‖deriv g z‖ : ℂ))) :=
      (hslope z hz).div ((Complex.continuous_ofReal.tendsto _).comp (hslope z hz).norm) hn0
    have h3 : cis (m.argument z - f.argument (g z)) = deriv g z / (‖deriv g z‖ : ℂ) := by
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz)]
        with w hw hwH
      exact hcis z (hsub hz) w (hsub hwH) (Ne.symm hw)
    refine ⟨hd0, ?_⟩
    rw [h3, mul_div_cancel₀ _ hn0]
  intro x hx
  have hx0 : x < 0 := by
    have : 0 < (-1:ℝ) * x := hx
    linarith
  set δ : ℝ := -x/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hre : ∀ w ∈ Metric.ball (x:ℂ) δ, w.re < 0 := by
    intro w hw
    have h1 : |(w - x).re| < δ :=
      lt_of_le_of_lt (abs_re_le_norm _) (by rwa [← dist_eq_norm])
    rw [sub_re, ofReal_re] at h1
    have := (abs_lt.1 h1).2
    linarith
  have hbase : ∀ w ∈ Metric.ball (x:ℂ) δ, 0 ≤ w.im → w ∈ closure H \ {0} := by
    intro w hw hw0
    refine N29_8.mem_base hw0 fun e => ?_
    have := hre w hw
    rw [e] at this
    simp at this
  have hBH : Metric.ball (x:ℂ) δ ∩ QuantumZipper.H ⊆ H := fun w hw => hw.2
  have him0 : ∀ t ∈ Ioo (x - δ) (x + δ),
      Tendsto (fun z => (g z).im) (𝓝[QuantumZipper.H] (t:ℂ)) (𝓝 0) := by
    intro t ht
    have ht0 : t < 0 := by
      have := ht.2
      rw [hδ] at this
      linarith
    have htb : (t:ℂ) ∈ closure H \ {0} :=
      N29_8.mem_base (by simp) (by simpa using ht0.ne)
    have h1 : Tendsto g (𝓝[H] (t:ℂ)) (𝓝 (g t)) := (hgc t htb).mono_left (nhdsWithin_mono _ hsub)
    have h2 := (Complex.continuous_im.tendsto _).comp h1
    rw [(hneg t ht0).1] at h2
    exact h2
  obtain ⟨G, hGd, hGe, hGr, -, hGi⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := g) hδ0
    (hgd.mono hBH) (fun w hw => hgH hw.2) (hgi.mono (hBH.trans hsub)) him0
  have hball : IsOpen (Metric.ball (x:ℂ) δ) := Metric.isOpen_ball
  have hxB : (x:ℂ) ∈ Metric.ball (x:ℂ) δ := Metric.mem_ball_self hδ0
  -- the extension equals `g` on the closed half ball
  have hGg : ∀ w ∈ Metric.ball (x:ℂ) δ, 0 ≤ w.im → G w = g w := by
    intro w hw hw0
    have hwb := hbase w hw hw0
    have hne : (𝓝[Metric.ball (x:ℂ) δ ∩ H] w).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hball.inter_closure ⟨hw, hwb.1⟩
    have h1 : Tendsto G (𝓝[Metric.ball (x:ℂ) δ ∩ H] w) (𝓝 (G w)) :=
      ((hGd w hw).differentiableAt (hball.mem_nhds hw)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[Metric.ball (x:ℂ) δ ∩ H] w) (𝓝 (g w)) :=
      (hgc w hwb).mono_left (nhdsWithin_mono _ fun u hu => hsub hu.2)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hGe hu
  have hsd : HasStrictDerivAt G (deriv G x) (x:ℂ) :=
    ((hGd.analyticOnNhd hball) _ hxB).hasStrictDerivAt
  set c : ℂ := deriv G x with hc
  have hc0 : c ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hball hGd hGi hxB
  have hcim : c.im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (G t).im) c.im x := by
      have := (hsd.hasDerivAt).comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x this
    have h2 : HasDerivAt (fun t : ℝ => (G t).im) 0 x := by
      refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
      have : ∀ᶠ t : ℝ in 𝓝 x, (t:ℂ) ∈ Metric.ball (x:ℂ) δ :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hball.mem_nhds hxB)
      filter_upwards [this] with t ht
      exact hGr _ ht (by simp)
    exact h1.unique h2
  have hcre : 0 < c.re := by
    have h1 : HasDerivAt (fun t : ℝ => (G ((x:ℂ) + t*I)).im) c.re 0 := by
      have hi : HasDerivAt (fun t : ℝ => (x:ℂ) + t*I) I 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const I).const_add (x:ℂ)
      have hG' : HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)
          ((x:ℂ) + (0:ℝ)*I) := by
        have e : (x:ℂ) + (0:ℝ)*I = x := by simp
        rw [e]
        exact (hsd.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hG'.comp_hasDerivAt (0:ℝ) hi)
      have e : Complex.imCLM (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) I)
          = c.re := by
        simp [Complex.mul_im]
      rw [e] at h3
      exact h3
    have h0 : (G ((x:ℂ) + (0:ℝ)*I)).im = 0 := by
      have e : (x:ℂ) + (0:ℝ)*I = x := by simp
      rw [e]
      exact hGr _ hxB (by simp)
    have hnn : 0 ≤ c.re := by
      have hs := hasDerivAt_iff_tendsto_slope.1 h1
      have hs' : Tendsto (slope (fun t : ℝ => (G ((x:ℂ) + t*I)).im) 0) (𝓝[>] 0) (𝓝 c.re) :=
        hs.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
      refine ge_of_tendsto hs' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
      have htB : (x:ℂ) + t*I ∈ Metric.ball (x:ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact ht.2
      have htH : (x:ℂ) + t*I ∈ H := by
        change 0 < ((x:ℂ) + t*I).im
        simpa using ht.1
      have hpos : 0 < (G ((x:ℂ) + t*I)).im := by
        rw [hGe ⟨htB, htH⟩]
        exact hgH htH
      rw [slope_def_field, h0, sub_zero, sub_zero]
      exact (div_pos hpos ht.1).le
    refine lt_of_le_of_ne hnn fun e => hc0 ?_
    exact Complex.ext (by simpa using e.symm) (by simpa using hcim)
  have hcpos : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hcim])
  -- divided differences of `g` are close to `c`
  have hev := hsd.hasStrictFDerivAt.isLittleO.def
    (show (0:ℝ) < ‖c‖/2 by have := norm_pos_iff.2 hc0; linarith)
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr, hrr1, hrδ⟩ : ∃ r > 0, r ≤ r1 ∧ r ≤ δ :=
    ⟨min r1 δ, lt_min hr1 hδ0, min_le_left _ _, min_le_right _ _⟩
  set B : Set ℂ := Metric.ball (x:ℂ) r ∩ {w | 0 ≤ w.im} with hB
  have hBb : ∀ w ∈ B, w ∈ closure H \ {0} ∧ G w = g w := fun w hw =>
    ⟨hbase w (Metric.ball_subset_ball hrδ hw.1) hw.2,
      hGg w (Metric.ball_subset_ball hrδ hw.1) hw.2⟩
  have hq : ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ‖(g w - g z)/(w - z)/c - 1‖ ≤ 1/2 := by
    intro z hz w hw hne
    have hp : dist (w, z) ((x:ℂ), (x:ℂ)) < r1 := by
      rw [Prod.dist_eq]
      exact (max_lt hw.1 hz.1).trans_le hrr1
    have h2 := h1 hp
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    rw [(hBb w hw).2, (hBb z hz).2] at h2
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
    have e : (g w - g z)/(w - z)/c - 1 = (g w - g z - (w - z) * c)/((w - z) * c) := by
      field_simp
    have hpos : 0 < ‖(w - z) * c‖ := norm_pos_iff.2 (mul_ne_zero hwz hc0)
    rw [e, norm_div, div_le_iff₀ hpos, norm_mul]
    linarith
  have hslit : ∀ u : ℂ, ‖u - 1‖ ≤ 1/2 → u ∈ Complex.slitPlane := by
    intro u hu
    refine Or.inl ?_
    have h3 := (abs_le.1 ((abs_re_le_norm (u - 1)).trans hu)).1
    rw [sub_re, one_re] at h3
    linarith
  -- the difference of the turns is the principal argument of the divided difference
  have key : ∀ z ∈ B, ∀ w ∈ B, z ≠ w →
      m.turn z w - f.turn (g z) (g w) = ((g w - g z)/(w - z)/c).arg := by
    intro z hz w hw hne
    set σ : ℝ := if 0 ≤ (w - z).re then 1 else -1 with hσ
    set x1 : ℝ := x - σ*(r/4) with hx1
    set x2 : ℝ := x + σ*(r/4) with hx2
    have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    have hmemr : ∀ y : ℝ, |y - x| < r → (y:ℂ) ∈ B := by
      intro y hy
      refine ⟨?_, by simp⟩
      rwa [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1B : (x1:ℂ) ∈ B := hmemr x1 (by
      rw [hx1, sub_sub_cancel_left, abs_neg, abs_mul, hσ1, one_mul, abs_of_pos (by positivity)]
      linarith)
    have h2B : (x2:ℂ) ∈ B := hmemr x2 (by
      rw [hx2, add_sub_cancel_left, abs_mul, hσ1, one_mul, abs_of_pos (by positivity)]
      linarith)
    set Z : ℝ → ℂ := fun t => (1 - t) • z + t • (x1:ℂ) with hZ
    set W : ℝ → ℂ := fun t => (1 - t) • w + t • (x2:ℂ) with hW
    have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_halfSpace_im_ge 0)
    have hZB : ∀ t ∈ Icc (0:ℝ) 1, Z t ∈ B := fun t ht =>
      hBc hz h1B (by linarith [ht.2]) ht.1 (by ring)
    have hWB : ∀ t ∈ Icc (0:ℝ) 1, W t ∈ B := fun t ht =>
      hBc hw h2B (by linarith [ht.2]) ht.1 (by ring)
    have hZW : ∀ t ∈ Icc (0:ℝ) 1, Z t ≠ W t := by
      intro t ht e
      have e' : (1 - t) • (w - z) + t • ((x2:ℂ) - x1) = 0 := by
        have : W t - Z t = 0 := by rw [e, sub_self]
        rw [← this, hW, hZ]
        module
      have eim := congrArg Complex.im e'
      have ere := congrArg Complex.re e'
      simp only [add_im, smul_im, sub_im, ofReal_im, sub_self, smul_zero, add_zero, smul_eq_mul,
        mul_zero, zero_im] at eim
      simp only [add_re, smul_re, sub_re, ofReal_re, smul_eq_mul, zero_re] at ere
      have h21 : x2 - x1 = σ*(r/2) := by rw [hx1, hx2]; ring
      rw [h21] at ere
      rw [sub_re] at hσ
      rcases ht.2.lt_or_eq with ht1 | ht1
      · have him : w.im - z.im = 0 := (mul_eq_zero.1 eim).resolve_left (by linarith)
        by_cases hs : 0 ≤ w.re - z.re
        · rw [hσ, if_pos hs] at ere
          have h4 : 0 ≤ (1 - t) * (w.re - z.re) := mul_nonneg (by linarith) hs
          have h5 : t = 0 := by
            have : t * (r/2) ≤ 0 := by linarith
            have := ht.1
            nlinarith
          rw [h5] at ere
          have h6 : w.re - z.re = 0 := by linarith
          exact hne (Complex.ext (by linarith) (by linarith))
        · rw [hσ, if_neg hs] at ere
          have h4 : (1 - t) * (w.re - z.re) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (not_le.1 hs)
          have : 0 ≤ t * (r/2) := mul_nonneg ht.1 (by linarith)
          linarith
      · rw [ht1] at ere
        have : σ*(r/2) = 0 := by linarith
        have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ1; simp at hσ1
        exact (mul_ne_zero hσ0 (by positivity : (r/2:ℝ) ≠ 0)) this
    have hZc : Continuous Z := by rw [hZ]; fun_prop
    have hWc : Continuous W := by rw [hW]; fun_prop
    set D : ℝ → ℝ := fun t => (m.turn (Z t) (W t) - f.turn (g (Z t)) (g (W t)))
      - ((g (W t) - g (Z t))/(W t - Z t)/c).arg with hD
    have hZm : MapsTo Z (Icc 0 1) (closure H \ {0}) := fun t ht => (hBb _ (hZB t ht)).1
    have hWm : MapsTo W (Icc 0 1) (closure H \ {0}) := fun t ht => (hBb _ (hWB t ht)).1
    have hgZ : ContinuousOn (fun t => g (Z t)) (Icc 0 1) := hgc.comp hZc.continuousOn hZm
    have hgW : ContinuousOn (fun t => g (W t)) (Icc 0 1) := hgc.comp hWc.continuousOn hWm
    have hDc : ContinuousOn D (Icc 0 1) := by
      have hmt : ContinuousOn (fun t => m.turn (Z t) (W t)) (Icc 0 1) :=
        hmv.2.2.2.2.1.comp (hZc.prodMk hWc).continuousOn
          fun t ht => ⟨hZm ht, hWm ht, hZW t ht⟩
      have hft : ContinuousOn (fun t => f.turn (g (Z t)) (g (W t))) (Icc 0 1) :=
        hfv.2.2.2.2.1.comp (hgZ.prodMk hgW)
          fun t ht => ⟨hgm (hZm ht), hgm (hWm ht), fun e => hZW t ht (hgi (hZm ht) (hWm ht) e)⟩
      have hqc : ContinuousOn (fun t => (g (W t) - g (Z t))/(W t - Z t)/c) (Icc 0 1) :=
        ((hgW.sub hgZ).div (hWc.sub hZc).continuousOn
          fun t ht => sub_ne_zero.2 (hZW t ht).symm).div_const c
      refine (hmt.sub hft).sub fun t ht => ?_
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (f := fun t => (g (W t) - g (Z t))/(W t - Z t)/c)
        (Complex.continuousAt_arg (hslit _ (hq _ (hZB t ht) _ (hWB t ht) (hZW t ht)))) (hqc t ht)
    have hcos : ∀ t ∈ Icc (0:ℝ) 1, Real.cos (D t) = 1 := by
      intro t ht
      have h3 := hcis _ (hZm ht) _ (hWm ht) (hZW t ht)
      set u : ℂ := (g (W t) - g (Z t))/(W t - Z t) with hu
      have hu0 : u ≠ 0 := div_ne_zero
        (sub_ne_zero.2 fun e => hZW t ht (hgi (hZm ht) (hWm ht) e.symm))
        (sub_ne_zero.2 (hZW t ht).symm)
      have h4 : ArgOf (u/c).arg (u/c) := by
        refine ⟨div_ne_zero hu0 hc0, ?_⟩
        unfold cis
        rw [Complex.norm_mul_exp_arg_mul_I]
      have h7 : cis (u/c).arg = u / (‖u‖ : ℂ) := by
        have hcn : (‖c‖ : ℂ) = c := by
          conv_rhs => rw [hcpos]
          congr 1
          conv_lhs => rw [hcpos]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcre]
        have h8 := h4.2
        have hn : (‖u/c‖ : ℂ) ≠ 0 := by
          exact_mod_cast (norm_ne_zero_iff.2 h4.1)
        have h9 : cis (u/c).arg = (u/c) / (‖u/c‖ : ℂ) := by
          rw [eq_div_iff hn, mul_comm]
          exact h8.symm
        rw [h9, norm_div, ofReal_div, hcn]
        field_simp
      have h10 : cis (D t) = 1 := by
        have e : cis (D t) = cis (m.turn (Z t) (W t) - f.turn (g (Z t)) (g (W t))) / cis (u/c).arg := by
          unfold cis
          rw [← Complex.exp_sub]
          congr 1
          simp only [hD, hu]
          push_cast
          ring
        rw [e, h3, h7, div_self]
        exact div_ne_zero hu0 (by exact_mod_cast (norm_ne_zero_iff.2 hu0))
      have h11 := congrArg Complex.re h10
      unfold cis at h11
      rwa [Complex.exp_ofReal_mul_I_re, one_re] at h11
    have hD1 : D 1 = 0 := by
      have hZ1 : Z 1 = x1 := by rw [hZ]; simp
      have hW1 : W 1 = x2 := by rw [hW]; simp
      have hx12 : x1 ≠ x2 := by
        have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ1; simp at hσ1
        intro e
        have : σ*(r/2) = 0 := by
          have h21 : x2 - x1 = σ*(r/2) := by rw [hx1, hx2]; ring
          linarith
        exact (mul_ne_zero hσ0 (by positivity : (r/2:ℝ) ≠ 0)) this
      have hxneg : ∀ y : ℝ, (y:ℂ) ∈ B → y < 0 := by
        intro y hy
        simpa using hre _ (Metric.ball_subset_ball hrδ hy.1)
      have hgreal : ∀ y : ℝ, y < 0 → g y = ((g y).re : ℂ) := fun y hy =>
        Complex.ext (by simp) (by simp [(hneg y hy).1])
      -- the turns agree at two negative reals
      have hturn : ∀ y1 y2 : ℝ, y1 < 0 → y2 < 0 → y1 ≠ y2 →
          m.turn y1 y2 = f.turn (g y1) (g y2) := by
        have hread : ∀ y : ℝ, y < 0 → ∃ s, m.liftMap y = a.pos s := by
          intro y hy
          have hm1 : m.chart (realPt y) ∈ bank m.chart .left :=
            mem_image_of_mem _ (mem_image_of_mem _ (show y ∈ Side.left.ray by
              change 0 < (-1:ℝ) * y
              linarith))
          rw [← hmb] at hm1
          obtain ⟨_, ⟨s, rfl⟩, e⟩ := hm1
          refine ⟨s, ?_⟩
          change unpack (m.chart (realPt y)) = a.pos s
          rw [← e, unpack_packed]
        have hyb : ∀ y : ℝ, y < 0 → (y:ℂ) ∈ closure H \ {0} := fun y hy =>
          N29_8.mem_base (by simp) (by simpa using hy.ne)
        have hord : ∀ y1 y2 : ℝ, y1 < 0 → y2 < 0 → ∀ s t : ℝ, s < t →
            m.liftMap y1 = a.pos s → m.liftMap y2 = a.pos t →
            m.turn y1 y2 = f.turn (g y1) (g y2) := by
          intro y1 y2 hy1 hy2 s t hst e1 e2
          have hray : ∀ y : ℝ, y < 0 → y ∈ Side.left.ray := fun y hy => by
            change 0 < (-1:ℝ) * y
            linarith
          have hm2 := hma s (haI ▸ mem_univ s) t (haI ▸ mem_univ t) hst y1 (hray _ hy1) y2
            (hray _ hy2) e1 e2
          have hf2 := hfa s (haI ▸ mem_univ s) t (haI ▸ mem_univ t) hst (g y1).re
            (hray _ (hneg _ hy1).2) (g y2).re (hray _ (hneg _ hy2).2)
            (by rw [← hgreal y1 hy1, hlift _ (hyb _ hy1), e1])
            (by rw [← hgreal y2 hy2, hlift _ (hyb _ hy2), e2])
          rw [← hgreal y1 hy1, ← hgreal y2 hy2] at hf2
          linarith
        intro y1 y2 hy1 hy2 hne12
        obtain ⟨s, e1⟩ := hread y1 hy1
        obtain ⟨t, e2⟩ := hread y2 hy2
        have hst : s ≠ t := by
          intro e
          have h12 : m.liftMap y1 = m.liftMap y2 := by rw [e1, e2, e]
          have hc1 : ∀ y : ℝ, y < 0 → ∀ s, m.liftMap y = a.pos s →
              m.chart (pt (y:ℂ)) = packed (a.pos s) := by
            intro y hy s' es
            have hm1 : m.chart (realPt y) ∈ bank m.chart .left :=
              mem_image_of_mem _ (mem_image_of_mem _ (show y ∈ Side.left.ray by
                change 0 < (-1:ℝ) * y
                linarith))
            rw [← hmb] at hm1
            obtain ⟨_, ⟨s'', rfl⟩, e'⟩ := hm1
            have : m.liftMap y = a.pos s'' := by
              change unpack (m.chart (realPt y)) = a.pos s''
              rw [← e', unpack_packed]
            rw [es] at this
            rw [this]
            exact e'.symm
          have hcc : m.chart (pt (y1:ℂ)) = m.chart (pt (y2:ℂ)) := by
            rw [hc1 y1 hy1 s e1, hc1 y2 hy2 t e2, e]
          have hmemcl : ∀ y : ℝ, y < 0 → pt (y:ℂ) ∈ closure half := fun y hy =>
            image_closure_subset_closure_image (s := H) OnePoint.continuous_coe
              (mem_image_of_mem _ (hyb y hy).1)
          have := hmv.2.2.2.1.injOn (hmemcl _ hy1) (hmemcl _ hy2) hcc
          exact hne12 (ofReal_injective (OnePoint.coe_injective this))
        rcases hst.lt_or_gt with h | h
        · exact hord y1 y2 hy1 hy2 s t h e1 e2
        · have h3 := hord y2 y1 hy2 hy1 t s h e2 e1
          have hm3 := (hmv.2.2.2.2.2 _ (hyb _ hy1) _ (hyb _ hy2)
            (fun e => hne12 (ofReal_injective e))).2
          have hf3 := (hfv.2.2.2.2.2 _ (hgm (hyb _ hy1)) _ (hgm (hyb _ hy2))
            (fun e => hne12 (ofReal_injective (hgi (hyb _ hy1) (hyb _ hy2) e)))).2
          rw [hm3, hf3]
          exact h3
      have hn1 := hxneg x1 h1B
      have hn2 := hxneg x2 h2B
      have h3 := hturn x1 x2 hn1 hn2 hx12
      have harg : ((g x2 - g x1)/((x2:ℂ) - x1)/c).arg = 0 := by
        have h4 : (g x2 - g x1)/((x2:ℂ) - x1)/c =
            ((((g x2).re - (g x1).re)/(x2 - x1)/c.re : ℝ) : ℂ) := by
          conv_lhs => rw [hgreal x1 hn1, hgreal x2 hn2, hcpos]
          push_cast
          rfl
        have h5 := hq _ h1B _ h2B (fun e => hx12 (ofReal_injective e))
        have h6 := hslit _ h5
        rw [h4] at h6 ⊢
        refine Complex.arg_ofReal_of_nonneg ?_
        rcases h6 with h6 | h6
        · rw [ofReal_re] at h6
          exact h6.le
        · exact absurd (ofReal_im _) h6
      simp only [hD, hZ1, hW1, h3, harg, sub_self]
    have h0 := eq_of_cos_one hDc hcos hD1
    have hZ0 : Z 0 = z := by rw [hZ]; simp
    have hW0 : W 0 = w := by rw [hW]; simp
    simp only [hD, hZ0, hW0] at h0
    exact sub_eq_zero.1 h0
  -- pass to the diagonal and then to the boundary point
  have hval : ∀ z ∈ Metric.ball (x:ℂ) r ∩ H,
      m.argument z - f.argument (g z) = (deriv g z / c).arg := by
    intro z hz
    have hzB : z ∈ B := ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
    have hBn : ∀ᶠ w in 𝓝[≠] z, w ∈ B ∧ w ≠ z := by
      have h3 : Metric.ball (x:ℂ) r ∩ H ∈ 𝓝 z := (Metric.isOpen_ball.inter hopen).mem_nhds hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with w hw hne
      exact ⟨⟨hw.1, le_of_lt (show 0 < w.im from hw.2)⟩, hne⟩
    have h4 : ‖deriv g z / c - 1‖ ≤ 1/2 := by
      refine le_of_tendsto (((hslope z hz.2).div_const c).sub_const 1).norm ?_
      filter_upwards [hBn] with w hw
      exact hq z hzB w hw.1 (Ne.symm hw.2)
    have h5 : Tendsto (fun w => ((g w - g z)/(w - z)/c).arg) (𝓝[≠] z) (𝓝 (deriv g z / c).arg) :=
      (Complex.continuousAt_arg (hslit _ h4)).tendsto.comp ((hslope z hz.2).div_const c)
    refine tendsto_nhds_unique ((htend z hz.2).congr' ?_) h5
    filter_upwards [hBn] with w hw
    exact key z hzB w hw.1 (Ne.symm hw.2)
  have hdc : ContinuousAt (fun z => (deriv G z / c).arg) (x:ℂ) := by
    have h3 : ContinuousAt (deriv G) (x:ℂ) :=
      ((hGd.deriv hball).continuousOn).continuousAt (hball.mem_nhds hxB)
    have h4 : deriv G x / c = 1 := by rw [← hc, div_self hc0]
    refine ContinuousAt.comp (g := Complex.arg) ?_ (h3.div_const c)
    rw [h4]
    exact Complex.continuousAt_arg Complex.one_mem_slitPlane
  have h6 : Tendsto (fun z => (deriv G z / c).arg) (𝓝[H] (x:ℂ)) (𝓝 0) := by
    have h7 := hdc.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [← hc, div_self hc0, Complex.arg_one] at h7
  refine h6.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x:ℂ) hr),
    self_mem_nhdsWithin] with z hz hzH
  rw [hval z ⟨hz, hzH⟩]
  have hzδ : z ∈ Metric.ball (x:ℂ) δ := Metric.ball_subset_ball hrδ hz
  have h8 : G =ᶠ[𝓝 z] g := by
    filter_upwards [(hball.inter hopen).mem_nhds ⟨hzδ, hzH⟩] with u hu
    exact hGe hu
  rw [h8.deriv_eq]

end IGBlueprint.Lib.N34_3
