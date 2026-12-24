import IGBlueprint.Lib.Koebe

/-! Uniqueness of the normalized map of a ring onto the unit disc with a compact set removed. The map is normalized
at the outer point 1: it tends to 1 there and at no other point of the outer circle. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology

namespace IGBlueprint.Lib.N79_1Ring

/-- The open ring between the circles of radius `r` and 1. -/
def ann (r : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}

/-- `k` maps the ring into the disc without `K`, tends to the outer circle at the outer edge and to `K` at the inner
edge, tends to 1 at the outer point 1 and at no other outer point. -/
structure RingGood (K : Set ℂ) (r : ℝ) (k : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ k (ann r)
  inj : InjOn k (ann r)
  maps : MapsTo k (ann r) (ball 0 1 \ K)
  outer : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖
  inner : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε
  base : Tendsto k (𝓝[ann r] 1) (𝓝 1)
  only : ∀ c : ℂ, ‖c‖ = 1 → c ≠ 1 → ¬Tendsto k (𝓝[ann r] c) (𝓝 1)

variable {r : ℝ}

theorem isOpen_ann (r : ℝ) : IsOpen (ann r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A ring is the image of a rectangle. -/
theorem isPreconnected_ring {a b : ℝ} (ha : 0 ≤ a) : IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
      = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have h0 : 0 ≤ t := ha.trans ht.1.le
      have : ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = t := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
      exact ⟨by rw [this]; exact ht.1, by rw [this]; exact ht.2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- An injective holomorphic function has a nonzero derivative. -/
theorem deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k U)
    (hi : InjOn k U) {z : ℂ} (hz : z ∈ U) : deriv k z ≠ 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z hz
  have hm : MapsTo (fun w : ℂ => z + (ε : ℂ) * w) (ball 0 1) U := by
    intro w hw
    apply hb
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left hw hε).trans_eq (mul_one ε)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn := Koebe.deriv_ne_zero (g := fun w => k (z + (ε : ℂ) * w))
    (hd.comp (by fun_prop) hm)
    (fun a ha b hb' hab => by
      have := hi (hm ha) (hm hb') hab
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hε.ne') (add_left_cancel this)) h0
  intro h
  apply hn
  have hk : HasDerivAt k (deriv k z) (z + (ε : ℂ) * 0) := by
    rw [mul_zero, add_zero]
    exact (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hl : HasDerivAt (fun w : ℂ => z + (ε : ℂ) * w) (ε : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add z
  have := hk.comp 0 hl
  rw [h, zero_mul] at this
  exact this.deriv

theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k U)
    (hi : InjOn k U) {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (k '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have ha : AnalyticAt ℂ k z := hd.analyticAt (hU.mem_nhds (hWU hz))
  have hs : HasStrictDerivAt k (deriv k z) z := ha.hasStrictFDerivAt.hasStrictDerivAt
  have h := hs.map_nhds_eq (deriv_ne_zero_of_injOn hU hd hi (hWU hz))
  rw [← h]
  exact image_mem_map (hW.mem_nhds hz)

/-- The inverse of an injective holomorphic function is holomorphic. -/
theorem differentiableOn_invFunOn {U : Set ℂ} (hU : IsOpen U) {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k U)
    (hi : InjOn k U) : DifferentiableOn ℂ (Function.invFunOn k U) (k '' U) := by
  set g := Function.invFunOn k U with hg
  have hV : IsOpen (k '' U) := isOpen_image_of_injOn hU hd hi hU Subset.rfl
  have hgk : ∀ w ∈ k '' U, g w ∈ U ∧ k (g w) = w := fun w hw =>
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  intro w hw
  have hc : ContinuousAt g w := by
    intro N hN
    obtain ⟨M, hMN, hMo, hzM⟩ := _root_.mem_nhds_iff.1 hN
    have ho : IsOpen (k '' (M ∩ U)) :=
      isOpen_image_of_injOn hU hd hi (hMo.inter hU) inter_subset_right
    have hwM : w ∈ k '' (M ∩ U) := ⟨g w, ⟨hzM, (hgk w hw).1⟩, (hgk w hw).2⟩
    refine mem_map.2 (mem_of_superset (ho.mem_nhds hwM) ?_)
    rintro _ ⟨x, ⟨hxM, hxU⟩, rfl⟩
    have : g (k x) = x := hi.leftInvOn_invFunOn hxU
    exact hMN (by rw [this]; exact hxM)
  have hz := (hgk w hw).1
  exact (HasDerivAt.of_local_left_inverse hc
    (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt (deriv_ne_zero_of_injOn hU hd hi hz)
    (mem_of_superset (hV.mem_nhds hw) fun y hy => (hgk y hy).2)).differentiableAt.differentiableWithinAt

/-- The closed ring of width `δ` from both edges. -/
def mid (r δ : ℝ) : Set ℂ := {z | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ}

theorem isCompact_mid (r δ : ℝ) (hδ : 0 < δ) : IsCompact (mid r δ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  linarith [hz.2]

theorem mid_subset (hδ : 0 < δ) : mid r δ ⊆ ann r := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- A compact part of the ring stays away from both edges. -/
theorem subset_mid (hr : r < 1) {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ann r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ C ⊆ mid r δ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨δ₀, hδ₀, le_rfl, empty_subset _⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨min δ₀ (min (‖a‖ - r) (1 - ‖b‖)),
    lt_min hδ₀ (lt_min (sub_pos.2 (h ha).1) (sub_pos.2 (h hb).2)), min_le_left _ _, fun z hz => ?_⟩
  have h1 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ ‖a‖ - r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ 1 - ‖b‖ := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖a‖ ≤ ‖z‖ := hmin hz
  have h4 : ‖z‖ ≤ ‖b‖ := hmax hz
  exact ⟨by linarith, by linarith⟩

/-- A connected part of the ring that misses the middle lies near one edge. -/
theorem side {r δ : ℝ} (hrδ : r + δ ≤ 1 - δ) {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ mid r δ) :
    (∀ z ∈ S, ‖z‖ < r + δ) ∨ ∀ z ∈ S, 1 - δ < ‖z‖ := by
  have hd : Disjoint {z : ℂ | ‖z‖ < r + δ} {z : ℂ | 1 - δ < ‖z‖} :=
    disjoint_left.2 fun z h1 h2 => by
      have : ‖z‖ < r + δ := h1
      have : 1 - δ < ‖z‖ := h2
      linarith
  have hcov : S ⊆ {z : ℂ | ‖z‖ < r + δ} ∪ {z : ℂ | 1 - δ < ‖z‖} := fun z hz => by
    rcases lt_or_ge ‖z‖ (r + δ) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (not_le.1 fun h2 => h z hz ⟨h1, h2⟩)
  exact hS.subset_or_subset (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) hd hcov

/-- Points of the ring arbitrarily close to 1. -/
theorem neBot_one (hr : r < 1) : (𝓝[ann r] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (min ((1 - r) / 2) (1 / 2)) with ht
  have h0 : 0 < t := lt_min (half_pos hε) (lt_min (by linarith) (by norm_num))
  have h1 : t ≤ ε / 2 := min_le_left _ _
  have h2 : t ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2' : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖((1 - t : ℝ) : ℂ)‖ = |1 - t| := by rw [norm_real, Real.norm_eq_abs]
  refine ⟨((1 - t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [h3]
    exact lt_of_lt_of_le (show r < 1 - t by linarith) (le_abs_self _)
  · rw [h3, abs_lt]
    constructor <;> linarith
  · have : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg h0.le]
    linarith

variable {K : Set ℂ} {k k' : ℂ → ℂ} {ρ : ℝ}

/-- The image of the ring is closed in the disc without `K` and contains the outer collar. -/
theorem image_spec (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr : r < 1)
    (h : RingGood K r k) :
    closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r ∧ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} ⊆ k '' ann r := by
  have hcl : closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r := by
    rintro ζ ⟨hζ, hζ1, hζK⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
    choose z hz hzw using hw
    have hzb : ∀ n, z n ∈ closedBall (0 : ℂ) 1 := fun n => mem_closedBall_zero_iff.2 (hz n).2.le
    obtain ⟨z0, -, φ, hφ, hzlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzb
    have hkz : Tendsto (fun n => k (z (φ n))) atTop (𝓝 ζ) := by
      simp only [hzw]
      exact hlim.comp hφ.tendsto_atTop
    have hn : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 ‖z0‖) := hzlim.norm
    have h1 : r ≤ ‖z0‖ := ge_of_tendsto' hn fun n => (hz (φ n)).1.le
    have h2 : ‖z0‖ ≤ 1 := le_of_tendsto' hn fun n => (hz (φ n)).2.le
    rw [mem_ball_zero_iff] at hζ1
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · have hz0 : z0 ∈ ann r := ⟨h1, h2⟩
        have hc : Tendsto (fun n => k (z (φ n))) atTop (𝓝 (k z0)) :=
          ((h.holo.differentiableAt ((isOpen_ann r).mem_nhds hz0)).continuousAt.tendsto).comp hzlim
        exact ⟨z0, hz0, tendsto_nhds_unique hc hkz⟩
      · refine absurd ?_ hζK
        rw [← hK.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hin⟩ := h.inner (ε / 2) (half_pos hε)
        have he1 : ∀ᶠ n in atTop, ‖z (φ n)‖ < r + δ := hn.eventually (gt_mem_nhds (by linarith))
        have he2 : ∀ᶠ n in atTop, k (z (φ n)) ∈ ball ζ (ε / 2) := hkz.eventually (ball_mem_nhds _ (half_pos hε))
        obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
        obtain ⟨p, hp, hpd⟩ := hin _ (hz (φ n)) hn1
        rw [mem_ball] at hn2
        rw [← dist_eq_norm] at hpd
        refine ⟨p, hp, ?_⟩
        have := dist_triangle_left ζ p (k (z (φ n)))
        linarith
    · exfalso
      obtain ⟨δ, hδ, hout⟩ := h.outer ((1 - ‖ζ‖) / 2) (by linarith)
      have he1 : ∀ᶠ n in atTop, 1 - δ < ‖z (φ n)‖ := hn.eventually (lt_mem_nhds (by linarith))
      have he2 : ∀ᶠ n in atTop, ‖k (z (φ n))‖ < 1 - (1 - ‖ζ‖) / 2 :=
        hkz.norm.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
      exact absurd (hout _ (hz (φ n)) hn1) (not_lt.2 hn2.le)
  refine ⟨hcl, ?_⟩
  set U : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} with hU
  have hUB : U ⊆ ball 0 1 \ K := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun hzK => absurd hz.1 (not_lt.2 (hKρ z hzK))⟩
  have hVo : IsOpen (k '' ann r) := isOpen_image_of_injOn (isOpen_ann r) h.holo h.inj (isOpen_ann r) Subset.rfl
  have hne : (U ∩ k '' ann r).Nonempty := by
    have := neBot_one hr
    have hUev : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), k z ∈ {z : ℂ | ρ < ‖z‖} :=
      h.base.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hρ))
    obtain ⟨z, hz1, hz2⟩ := (hUev.and self_mem_nhdsWithin).exists
    exact ⟨k z, ⟨hz1, mem_ball_zero_iff.1 (h.maps hz2).1⟩, z, hz2, rfl⟩
  refine (isPreconnected_ring hρ0).subset_of_closure_inter_subset hVo hne ?_
  rintro ζ ⟨hζ, hζU⟩
  exact hcl ⟨hζ, hUB hζU⟩

/-- Two such maps have the same image. -/
theorem image_eq (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 ≤ r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k') : k '' ann r ⊆ k' '' ann r := by
  have s := image_spec hK hρ hρ0 hKρ hr h
  have s' := image_spec hK hρ hρ0 hKρ hr h'
  have hVo' : IsOpen (k' '' ann r) :=
    isOpen_image_of_injOn (isOpen_ann r) h'.holo h'.inj (isOpen_ann r) Subset.rfl
  have hV : IsPreconnected (k '' ann r) :=
    (isPreconnected_ring hr0).image k h.holo.continuousOn
  have hne : (k '' ann r ∩ k' '' ann r).Nonempty := by
    have hm : (((ρ + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
      have : ‖(((ρ + 1) / 2 : ℝ) : ℂ)‖ = (ρ + 1) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    exact ⟨_, s.2 hm, s'.2 hm⟩
  refine hV.subset_of_closure_inter_subset hVo' hne ?_
  rintro ζ ⟨hζ, z, hz, rfl⟩
  exact s'.1 ⟨hζ, h.maps hz⟩

/-- The change of ring variable sends each edge to itself. -/
theorem collar (hr0 : 0 ≤ r) (hr : r < 1) (h : RingGood K r k) (h' : RingGood K r k')
    (him : k '' ann r = k' '' ann r) (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ)
    {f g : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z)
    (hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z)
    (hfc : ContinuousOn f (ann r)) (hgc : ContinuousOn g (ann r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε) := by
  have hfg : ∀ z ∈ ann r, f (g z) = z := fun z hz =>
    h'.inj (hf _ (hg z hz).1).1 hz (by rw [(hf _ (hg z hz).1).2, (hg z hz).2])
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  set e := min ε ((1 - r) / 4) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have her : e ≤ (1 - r) / 4 := min_le_right _ _
  have hgm : IsCompact (g '' mid r e) := (isCompact_mid r e he0).image_of_continuousOn (hgc.mono (mid_subset he0))
  obtain ⟨d, hd0, hde, hdm⟩ := subset_mid hr hgm
    (image_subset_iff.2 fun z hz => (hg z (mid_subset he0 hz)).1) he0
  have hfm : IsCompact (f '' mid r d) := (isCompact_mid r d hd0).image_of_continuousOn (hfc.mono (mid_subset hd0))
  obtain ⟨d2, hd20, hd2e, hd2m⟩ := subset_mid hr hfm
    (image_subset_iff.2 fun z hz => (hf z (mid_subset hd0 hz)).1) he0
  -- the two collars of width `d`
  set Co : Set ℂ := {z | 1 - d < ‖z‖ ∧ ‖z‖ < 1} with hCo
  set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + d} with hCi
  have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hmiss : ∀ z ∈ ann r, z ∉ mid r d → f z ∉ mid r e := fun z hz hzm hfz =>
    hzm (hdm ⟨f z, hfz, hgf z hz⟩)
  have hsCo : IsPreconnected (f '' Co) :=
    (isPreconnected_ring (by linarith)).image f (hfc.mono hCoA)
  have hsCi : IsPreconnected (f '' Ci) := (isPreconnected_ring hr0).image f (hfc.mono hCiA)
  -- near 1 the change of variable is near the outer edge
  have hbase : ∃ z ∈ Co, 1 - e < ‖f z‖ := by
    have hk'm : IsCompact (k' '' mid r e) :=
      (isCompact_mid r e he0).image_of_continuousOn (h'.holo.continuousOn.mono (mid_subset he0))
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, ρ ≤ η ∧ η < 1 ∧ ∀ w ∈ k' '' mid r e, ‖w‖ ≤ η := by
      rcases (k' '' mid r e).eq_empty_or_nonempty with hem | hne
      · exact ⟨ρ, le_rfl, hρ, by simp [hem]⟩
      obtain ⟨w0, hw0, hmax⟩ := hk'm.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖w0‖ < 1 := by
        obtain ⟨x, hx, rfl⟩ := hw0
        exact mem_ball_zero_iff.1 (h'.maps (mid_subset he0 hx)).1
      exact ⟨max ρ ‖w0‖, le_max_left _ _, max_lt hρ h1, fun w hw => (hmax hw).trans (le_max_right _ _)⟩
    set U : Set ℂ := {z : ℂ | η < ‖z‖ ∧ ‖z‖ < 1} with hU
    have hUk : U ⊆ k' '' ann r := fun w hw =>
      (image_spec hK hρ hρ0 hKρ hr h').2 ⟨lt_of_le_of_lt hη0 hw.1, hw.2⟩
    set gi := Function.invFunOn k' (ann r) with hgi
    have hgic : ContinuousOn gi U :=
      (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).continuousOn.mono hUk
    have hS : IsPreconnected (gi '' U) := (isPreconnected_ring (hρ0.trans hη0)).image gi hgic
    have hSm : ∀ x ∈ gi '' U, x ∉ mid r e := by
      rintro _ ⟨w, hw, rfl⟩ hm
      have hk : k' (gi w) = w := Function.invFunOn_eq (hUk hw)
      exact absurd hw.1 (not_lt.2 (hη.2 w ⟨gi w, hm, hk⟩))
    have := neBot_one hr
    have hnear : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - e < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    have hk'U : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k' z‖ :=
      h'.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    obtain ⟨x, ⟨hx1, hxA⟩, hx2⟩ := (hnear.and hk'U).exists
    have hxU : k' x ∈ U := ⟨hx2, mem_ball_zero_iff.1 (h'.maps hxA).1⟩
    have hxS : x ∈ gi '' U := ⟨k' x, hxU, h'.inj.leftInvOn_invFunOn hxA⟩
    have hout : ∀ x ∈ gi '' U, 1 - e < ‖x‖ := by
      rcases side (by linarith) hS hSm with hin | hout
      · exact absurd (hin x hxS) (not_lt.2 (by linarith))
      · exact hout
    have hkU : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
      h.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    have hnear' : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - d < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    obtain ⟨z, ⟨hz1, hzA⟩, hz2⟩ := (hnear'.and hkU).exists
    refine ⟨z, ⟨hz1, hzA.2⟩, hout _ ⟨k z, ⟨hz2, mem_ball_zero_iff.1 (h.maps hzA).1⟩, ?_⟩⟩
    rw [← (hf z hzA).2]
    exact h'.inj.leftInvOn_invFunOn (hf z hzA).1
  have hCoS : ∀ x ∈ f '' Co, 1 - e < ‖x‖ := by
    rcases side (r := r) (δ := e) (by linarith) hsCo (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCoA hz) fun hm => absurd hz.1 (not_lt.2 hm.2)) with hin | hout
    · obtain ⟨z, hz, h1⟩ := hbase
      exact absurd (hin _ ⟨z, hz, rfl⟩) (not_lt.2 (by linarith))
    · exact hout
  have hCiS : ∀ x ∈ f '' Ci, ‖x‖ < r + e := by
    rcases side (r := r) (δ := e) (by linarith) hsCi (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCiA hz) fun hm => absurd hz.2 (not_lt.2 hm.1)) with hin | hout
    · exact hin
    exfalso
    set t := r + d2 / 2 with ht
    have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have htA : (t : ℂ) ∈ ann r := ⟨by rw [htn]; linarith, by rw [htn]; linarith⟩
    have hft := hfg _ htA
    have hgt := (hg _ htA).1
    have htl : ‖(t : ℂ)‖ < r + d2 := by rw [htn]; linarith
    by_cases hm : g t ∈ mid r d
    · exact absurd (hd2m ⟨_, hm, hft⟩).1 (not_le.2 htl)
    rcases side (r := r) (δ := d) (by linarith) (isPreconnected_singleton (x := g t))
        (by rintro x rfl; exact hm) with h1 | h1
    · have := hout _ ⟨g t, ⟨hgt.1, h1 _ rfl⟩, hft⟩
      linarith
    · have := hCoS _ ⟨g t, ⟨h1 _ rfl, hgt.2⟩, hft⟩
      linarith
  refine ⟨d, hd0, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have := hCoS _ ⟨z, ⟨h1, hz.2⟩, rfl⟩
    linarith
  · have := hCiS _ ⟨z, ⟨hz.1, h1⟩, rfl⟩
    linarith

/-- A change of ring variable that keeps both edges does not increase the modulus. -/
theorem norm_le_of_edges (hr0 : 0 < r) {f : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r)
    (hd : DifferentiableOn ℂ f (ann r))
    (he : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε))
    {z : ℂ} (hz : z ∈ ann r) : ‖f z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := he (ε * r / 2) (by positivity)
  set s := min (min (δ / 2) ((‖z‖ - r) / 2)) (min ((1 - ‖z‖) / 2) (ε * r / 2)) with hs
  have hs0 : 0 < s := lt_min (lt_min (half_pos hδ) (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by positivity))
  have h1 : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : s ≤ (‖z‖ - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : s ≤ (1 - ‖z‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : s ≤ ε * r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set W : Set ℂ := {w | r + s < ‖w‖ ∧ ‖w‖ < 1 - s} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWc : closure W ⊆ mid r s := closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hWb : Bornology.IsBounded W := (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun w hw => by
    rw [mem_closedBall_zero_iff]; linarith [hw.2]
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hd.div differentiableOn_id hne
  have hdc : DiffContOnCl ℂ (fun w => f w / w) W :=
    ⟨hq.mono ((subset_closure.trans hWc).trans (mid_subset hs0)),
      hq.continuousOn.mono (hWc.trans (mid_subset hs0))⟩
  have hfr : ∀ w ∈ frontier W, ‖f w / w‖ ≤ 1 + ε := by
    intro w hw
    rw [hWo.frontier_eq] at hw
    have hwm := hWc hw.1
    have hwA := mid_subset hs0 hwm
    have hwn : r < ‖w‖ := hwA.1
    rw [norm_div, div_le_iff₀ (hr0.trans hwn)]
    have hfw := hf w hwA
    have hed : ‖w‖ = r + s ∨ ‖w‖ = 1 - s := by
      by_contra hc
      rw [not_or] at hc
      exact hw.2 ⟨lt_of_le_of_ne hwm.1 (Ne.symm hc.1), lt_of_le_of_ne hwm.2 hc.2⟩
    have hεr : ε * r ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left hwn.le hε.le
    have : (1 + ε) * ‖w‖ = ‖w‖ + ε * ‖w‖ := by ring
    rw [this]
    rcases hed with hed | hed
    · have := (h w hwA).2 (by linarith)
      linarith
    · have := hfw.2
      linarith
  have hzW : z ∈ closure W := subset_closure ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc hfr hzW
  rw [norm_div, div_le_iff₀ (hr0.trans hz.1)] at this
  have h5 : (1 + ε) * ‖z‖ = ‖z‖ + ε * ‖z‖ := by ring
  have h6 : ε * ‖z‖ ≤ ε := mul_le_of_le_one_right hε.le hz.2.le
  linarith

/-- The normalized ring map is unique. -/
theorem RingGood.unique (hK : IsClosed K) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 < r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k') : EqOn k k' (ann r) := by
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have him : k '' ann r = k' '' ann r :=
    Subset.antisymm (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h h') (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h' h)
  set f := fun z => Function.invFunOn k' (ann r) (k z) with hfd
  set g := fun z => Function.invFunOn k (ann r) (k' z) with hgd
  have hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z := fun z hz => by
    have : k z ∈ k' '' ann r := him ▸ mem_image_of_mem k hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z := fun z hz => by
    have : k' z ∈ k '' ann r := him ▸ mem_image_of_mem k' hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hfdiff : DifferentiableOn ℂ f (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).comp h.holo
      (fun z hz => him ▸ mem_image_of_mem k hz)
  have hgdiff : DifferentiableOn ℂ g (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h.holo h.inj).comp h'.holo
      (fun z hz => him.symm ▸ mem_image_of_mem k' hz)
  have hfz : ∀ z ∈ ann r, ‖f z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hf z hz).1) hfdiff
      (fun ε hε => collar hr0.le hr h h' him hK hρ'1 hρ'0 hKρ' hf hg hfdiff.continuousOn hgdiff.continuousOn hε) hz
  have hgz : ∀ z ∈ ann r, ‖g z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hg z hz).1) hgdiff
      (fun ε hε => collar hr0.le hr h' h him.symm hK hρ'1 hρ'0 hKρ' hg hf hgdiff.continuousOn hfdiff.continuousOn hε) hz
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  have heq : ∀ z ∈ ann r, ‖f z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hfz z hz) (by simpa [hgf z hz] using hgz _ (hf z hz).1)
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hfdiff.div differentiableOn_id hne
  have hq1 : ∀ w ∈ ann r, ‖f w / w‖ = 1 := fun w hw => by
    rw [norm_div, heq w hw, div_self (norm_ne_zero_iff.2 (hne w hw))]
  set z0 : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hz0
  have hz0A : z0 ∈ ann r := by
    have : ‖z0‖ = (r + 1) / 2 := by rw [hz0, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hconst : EqOn (fun w => f w / w) (Function.const ℂ (f z0 / z0)) (ann r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_ring hr0.le) (isOpen_ann r) hq hz0A
      (fun w hw => by simp only [Function.comp, mem_setOf_eq, hq1 w hw, hq1 z0 hz0A, le_refl])
  set c := f z0 / z0 with hc
  have hc1 : ‖c‖ = 1 := hq1 z0 hz0A
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hfc : ∀ w ∈ ann r, f w = c * w := fun w hw => by
    have := hconst hw
    simp only [Function.const_apply] at this
    rwa [div_eq_iff (hne w hw)] at this
  have hkk : ∀ w ∈ ann r, k w = k' (c * w) := fun w hw => by rw [← hfc w hw, (hf w hw).2]
  have hc_eq : c = 1 := by
    by_contra hcne
    refine h'.only c hc1 hcne ?_
    have hrot : ∀ w ∈ ann r, c⁻¹ * w ∈ ann r := fun w hw => by
      have : ‖c⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hc1, inv_one, one_mul]
      exact ⟨by rw [this]; exact hw.1, by rw [this]; exact hw.2⟩
    have ht : Tendsto (fun w => c⁻¹ * w) (𝓝[ann r] c) (𝓝[ann r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin hrot⟩
      have : Tendsto (fun w => c⁻¹ * w) (𝓝 c) (𝓝 (c⁻¹ * c)) := (continuous_const_mul c⁻¹).tendsto c
      rw [inv_mul_cancel₀ hc0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (h.base.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    show k (c⁻¹ * w) = k' w
    rw [hkk _ (hrot w hw), mul_inv_cancel_left₀ hc0]
  intro w hw
  rw [hkk w hw, hc_eq, one_mul]

end IGBlueprint.Lib.N79_1Ring
