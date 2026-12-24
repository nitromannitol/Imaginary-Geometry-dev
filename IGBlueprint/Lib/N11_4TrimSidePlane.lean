import IGBlueprint.Lib.N27_3_OrientPrefix
import InteractingSLE.Foundations.Topology.Schoenflies.Plane

/-! Node 11.4, the planar step of `side_near`: a crosscut of the upper half plane whose image is
deep, with its ends on a deep continuum off the image, cuts off a pocket with deep image. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- Two points of an open connected conjugation invariant set above the axis are joined by a
compact connected set of the set above the axis. -/
theorem upper_join {U : Set ℂ} (hUo : IsOpen U) (hU : IsPreconnected U) (hconj : ∀ w ∈ U, conj w ∈ U)
    {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) (hpi : 0 < p.im) (hqi : 0 < q.im) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ S ⊆ U ∩ {z | 0 < z.im} ∧ p ∈ S ∧ q ∈ S := by
  have hpc : IsPathConnected U := hUo.isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, hU⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn p hp q hq
  set φ : ℂ → ℂ := fun w => ⟨w.re, |w.im|⟩ with hφ
  have hφc : Continuous φ := by
    have : φ = fun w => (w.re : ℂ) + (|w.im| : ℝ) * I := by
      funext w
      apply Complex.ext <;> simp [hφ]
    rw [this]
    fun_prop
  have hφU : ∀ w ∈ U, φ w ∈ U := by
    intro w hw
    rcases le_total 0 w.im with h | h
    · have : φ w = w := Complex.ext rfl (abs_of_nonneg h)
      rw [this]; exact hw
    · have : φ w = conj w := Complex.ext (by simp [hφ]) (by simp [hφ, abs_of_nonpos h])
      rw [this]; exact hconj w hw
  set K := (fun t => φ (γ t)) '' univ with hK
  have hKc : IsCompact K := isCompact_univ.image (hφc.comp γ.continuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, -, rfl⟩
    exact hφU _ (hγ t)
  obtain ⟨δ, hδ, hthick⟩ := hKc.exists_cthickening_subset_open hUo hKU
  have hmemK : ∀ t, φ (γ t) ∈ K := fun t => ⟨t, mem_univ _, rfl⟩
  have hφp : φ p = p := Complex.ext rfl (abs_of_pos hpi)
  have hφq : φ q = q := Complex.ext rfl (abs_of_pos hqi)
  have hpK : p ∈ K := by
    have := hmemK 0
    rwa [γ.source, hφp] at this
  have hqK : q ∈ K := by
    have := hmemK 1
    rwa [γ.target, hφq] at this
  have hup : ∀ k ∈ K, 0 ≤ k.im := by
    rintro _ ⟨t, -, rfl⟩
    exact abs_nonneg _
  have hmem : ∀ k ∈ K, ∀ t ∈ Icc (0 : ℝ) δ, k + t * I ∈ U := by
    intro k hk t ht
    refine hthick (mem_cthickening_of_dist_le _ k δ K hk ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact ht.2
  set L := (fun k : ℂ => k + (δ : ℂ) * I) '' K with hL
  set Sp := (fun t : ℝ => p + t * I) '' Icc 0 δ with hSp
  set Sq := (fun t : ℝ => q + t * I) '' Icc 0 δ with hSq
  have hLc : IsPreconnected L := by
    have : IsPreconnected K := by
      rw [hK]
      haveI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
      exact isPreconnected_univ.image _ (hφc.comp γ.continuous).continuousOn
    exact this.image _ (by fun_prop : Continuous fun k : ℂ => k + (δ : ℂ) * I).continuousOn
  have hSpc : IsPreconnected Sp :=
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => p + t * I).continuousOn
  have hSqc : IsPreconnected Sq :=
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => q + t * I).continuousOn
  have hδI : δ ∈ Icc (0 : ℝ) δ := ⟨hδ.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  refine ⟨L ∪ Sp ∪ Sq, ?_, ?_, ?_, Or.inl (Or.inr ⟨0, h0I, by simp⟩), Or.inr ⟨0, h0I, by simp⟩⟩
  · exact ((hKc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))).union
      (isCompact_Icc.image (by fun_prop))
  · refine IsPreconnected.union (q + δ * I) (Or.inl ⟨q, hqK, rfl⟩) ⟨δ, hδI, rfl⟩ ?_ hSqc
    exact IsPreconnected.union (p + δ * I) ⟨p, hpK, rfl⟩ ⟨δ, hδI, rfl⟩ hLc hSpc
  · rintro z ((⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · refine ⟨hmem k hk δ hδI, ?_⟩
      have := hup k hk
      simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero]
      linarith
    · refine ⟨hmem p hpK t ht, ?_⟩
      have := ht.1
      simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero]
      linarith
    · refine ⟨hmem q hqK t ht, ?_⟩
      have := ht.1
      simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero]
      linarith

/-- The part of a small disc about a point of the unit circle outside the closed unit disc is
connected. -/
theorem ext_cap_preconnected {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsPreconnected ({z : ℂ | 1 < ‖z‖} ∩ ball z₀ δ) := by
  set k : ℝ := 1 - δ ^ 2 with hk
  have hk0 : 0 < k := by nlinarith
  set c : ℂ := z₀ / k with hc
  set R : ℝ := δ / k with hR
  set ι : ℂ → ℂ := fun w => (conj w)⁻¹ with hι
  have h0c : (0 : ℂ) ∉ ball c R := by
    rw [mem_ball, dist_zero_left, hc, hR, norm_div, hz₀, Complex.norm_real,
      Real.norm_of_nonneg hk0.le, not_lt, div_le_div_iff_of_pos_right hk0]
    exact hδ1.le
  have hne : ∀ w ∈ ball (0 : ℂ) 1 ∩ ball c R, w ≠ 0 := fun w hw h => h0c (h ▸ hw.2)
  have hs : normSq z₀ = 1 := by rw [normSq_eq_norm_sq, hz₀]; norm_num
  have hkey : ∀ w : ℂ, w ≠ 0 → (ι w ∈ ball z₀ δ ↔ w ∈ ball c R) := by
    intro w hw
    have hcw : conj w ≠ 0 := by simpa using hw
    have hn : 0 < normSq w := normSq_pos.2 hw
    have e1 : ι w - z₀ = (1 - z₀ * conj w) / conj w := by
      simp only [hι]; field_simp
    have e2 : w - c = (k * w - z₀) / k := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      rw [hc]; field_simp
    have hsq : ∀ (a : ℂ) (r : ℝ), 0 ≤ r → (‖a‖ < r ↔ normSq a < r ^ 2) := by
      intro a r hr
      rw [normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) hr]
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hsq _ _ hδ.le,
      hsq _ _ (by rw [hR]; positivity), e1, e2, map_div₀, map_div₀, normSq_conj, normSq_ofReal,
      div_lt_iff₀ hn, div_lt_iff₀ (by positivity)]
    have hR2 : R ^ 2 * (k * k) = δ ^ 2 := by rw [hR]; field_simp
    rw [hR2]
    have A : normSq (1 - z₀ * conj w) = 1 - 2 * (z₀.re * w.re + z₀.im * w.im) + normSq w := by
      have : normSq (1 - z₀ * conj w) =
          1 - 2 * (z₀.re * w.re + z₀.im * w.im) + normSq z₀ * normSq w := by
        simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
        ring
      rw [this, hs, one_mul]
    have B : normSq (k * w - z₀) = k ^ 2 * normSq w - 2 * k * (z₀.re * w.re + z₀.im * w.im) + 1 := by
      have : normSq (k * w - z₀) =
          k ^ 2 * normSq w - 2 * k * (z₀.re * w.re + z₀.im * w.im) + normSq z₀ := by
        simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
        ring
      rw [this, hs]
    rw [A, B]
    set s := z₀.re * w.re + z₀.im * w.im
    set n := normSq w
    have e3 : k ^ 2 * n - 2 * k * s + 1 - δ ^ 2 = k * (1 - 2 * s + n - δ ^ 2 * n) := by
      rw [hk]; ring
    constructor
    · intro h
      have : k * (1 - 2 * s + n - δ ^ 2 * n) < 0 := mul_neg_of_pos_of_neg hk0 (by linarith)
      linarith
    · intro h
      have : k * (1 - 2 * s + n - δ ^ 2 * n) < 0 := by linarith
      have := neg_of_mul_neg_right this hk0.le
      linarith
  have himage : {z : ℂ | 1 < ‖z‖} ∩ ball z₀ δ = ι '' (ball (0 : ℂ) 1 ∩ ball c R) := by
    have hinv : ∀ w : ℂ, ι (ι w) = w := fun w => by simp [hι]
    have hnorm : ∀ w : ℂ, ‖ι w‖ = ‖w‖⁻¹ := fun w => by simp [hι]
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at hz1; linarith
      have hιz : ι z ≠ 0 := by simpa [hι] using hz0
      refine ⟨ι z, ⟨?_, ?_⟩, hinv z⟩
      · rw [mem_ball, dist_zero_right, hnorm]
        exact inv_lt_one_of_one_lt₀ hz1
      · exact (hkey _ hιz).1 (by rwa [hinv])
    · rintro ⟨w, hw, rfl⟩
      have hw0 := hne w hw
      refine ⟨?_, (hkey w hw0).2 hw.2⟩
      have h1 : ‖w‖ < 1 := by simpa using hw.1
      show 1 < ‖ι w‖
      rw [hnorm]
      exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).2 h1
  rw [himage]
  refine ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image ι ?_
  refine ContinuousOn.inv₀ (Complex.continuous_conj.continuousOn) fun w hw => ?_
  simpa using hne w hw

/-- A point farther than a Jordan curve reaches is outside it. -/
theorem far_mem_jordanOut {J : Set ℂ} (hJ : IsJordanCurve J) {M : ℝ} (hM : 0 ≤ M)
    (hJM : ∀ z ∈ J, ‖z‖ ≤ M) {w : ℂ} (hw : M < ‖w‖) : w ∈ jordanOut J := by
  set S := (fun t : ℝ => (t : ℂ) * w) '' Ici 1 with hS
  have hw0 : 0 < ‖w‖ := hM.trans_lt hw
  have hn : ∀ t ∈ Ici (1 : ℝ), ‖(t : ℂ) * w‖ = t * ‖w‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)]
  have hsub : S ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded
      (isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * w).continuousOn)
      ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩ h
      have := hJM _ h
      rw [hn t ht] at this
      have : ‖w‖ ≤ t * ‖w‖ := le_mul_of_one_le_left hw0.le ht
      linarith
    · intro hb
      obtain ⟨C, hC⟩ := hb.exists_norm_le
      set t := max 1 ((C + 1) / ‖w‖) with ht
      have ht1 : t ∈ Ici (1 : ℝ) := show (1 : ℝ) ≤ t from le_max_left _ _
      have := hC _ ⟨t, ht1, rfl⟩
      rw [hn t ht1] at this
      have h2 : C + 1 ≤ t * ‖w‖ := (div_le_iff₀ hw0).1 (le_max_right _ _)
      linarith
  exact hsub ⟨1, self_mem_Ici, by simp⟩

/-- A piece of an injective path, run from `p` to `q`, is an arc. -/
theorem piece_arc {g : ℝ → ℂ} {p q : ℝ} (hpq : p ≠ q) (hc : ContinuousOn g (uIcc p q))
    (hi : InjOn g (uIcc p q)) :
    IsArcFrom (fun t => g (p + t * (q - p))) (g p) (g q) ∧
      arc (fun t => g (p + t * (q - p))) = g '' uIcc p q := by
  have himg : (fun t => p + t * (q - p)) '' Icc (0 : ℝ) 1 = uIcc p q := by
    rw [← segment_eq_uIcc, segment_eq_image']
    rfl
  have hmaps : MapsTo (fun t => p + t * (q - p)) (Icc (0 : ℝ) 1) (uIcc p q) := by
    rw [← himg]
    exact mapsTo_image _ _
  refine ⟨⟨hc.comp (by fun_prop : Continuous fun t : ℝ => p + t * (q - p)).continuousOn hmaps,
    ?_, by simp, by simp⟩, ?_⟩
  · intro s hs t ht h
    have := hi (hmaps hs) (hmaps ht) h
    exact mul_right_cancel₀ (sub_ne_zero.2 hpq.symm) (add_left_cancel this)
  · rw [arc, ← himg, image_image]

/-- **The pocket behind a crosscut is deep.** `f` is a continuous injective open map on the upper
half plane, `b` a crosscut of it from `x` to `y`, and `β` the image of the crosscut with its ends.
Let `K` be a continuum off the image of `f` holding both ends of `β`, with `K` and `β` in a disc,
and let `f` be shallow somewhere arbitrarily far out. Then `f` is deep on the whole pocket between
the crosscut and the axis, so every point of the axis between `x` and `y` is a limit of deep
points. -/
theorem pocket_deep {f : ℂ → ℂ} (hfc : ContinuousOn f {z | 0 < z.im})
    (hfi : InjOn f {z | 0 < z.im})
    (hfo : ∀ V ⊆ {z : ℂ | 0 < z.im}, IsOpen V → IsOpen (f '' V))
    {b : ℝ → ℂ} {x y : ℝ} (hb : IsArcFrom b x y) (hxy : x ≠ y)
    (hbH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (b t).im)
    {β : ℝ → ℂ} (hβc : ContinuousOn β (Icc 0 1)) (hβf : ∀ t ∈ Ioo (0 : ℝ) 1, β t = f (b t))
    {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKf : Disjoint K (f '' {z | 0 < z.im})) (h0 : β 0 ∈ K) (h1 : β 1 ∈ K)
    {ρ₀ ρ : ℝ} (hρ : ρ₀ < ρ) (hKρ : ∀ z ∈ K, ‖z‖ ≤ ρ₀) (hβρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ ≤ ρ₀)
    (hfar : ∀ R : ℝ, ∃ q : ℂ, 0 < q.im ∧ R < ‖q‖ ∧ ρ ≤ ‖f q‖) :
    ∀ r ∈ uIcc x y, (r : ℂ) ∈ closure {p : ℂ | 0 < p.im ∧ ‖f p‖ < ρ} := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  -- the doubled crosscut
  set b' : ℝ → ℂ := fun t => conj (b t) with hb'
  have hb'a : IsArcFrom b' x y :=
    ⟨Complex.continuous_conj.comp_continuousOn hb.1,
      fun s hs t ht h => hb.2.1 hs ht (star_injective h),
      by simp [hb', hb.2.2.1], by simp [hb', hb.2.2.2]⟩
  have hbim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (b t).im := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hb.2.2.1]; simp
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hb.2.2.2]; simp
    exact (hbH t ⟨h, h'⟩).le
  have hbint : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (b t).im → t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht h
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · rw [← e, hb.2.2.1] at h; simp at h
    · rw [e, hb.2.2.2] at h; simp at h
  have hbint' : ∀ t ∈ Icc (0 : ℝ) 1, (b t).im = 0 → b t = x ∨ b t = y := by
    intro t ht h
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · left; rw [← h', hb.2.2.1]
    rcases eq_or_lt_of_le ht.2 with h'' | h''
    · right; rw [h'', hb.2.2.2]
    exact absurd h (hbH t ⟨h', h''⟩).ne'
  set Γ := arc b ∪ arc b' with hΓdef
  have hΓ : IsJordanCurve Γ := by
    refine isJordanCurve_arc_union hb hb'a ?_
    rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    have h2 : (b t).im = -(b s).im := by
      have := congrArg Complex.im hst
      simp only [hb', conj_im] at this
      linarith
    have h3 : (b s).im = 0 := by linarith [hbim s hs, hbim t ht]
    exact hbint' s hs h3
  have hΓconj : ∀ w ∈ Γ, conj w ∈ Γ := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, ht, by simp [hb']⟩
  have hΓup : ∀ w ∈ Γ, 0 < w.im → ∃ t ∈ Ioo (0 : ℝ) 1, b t = w := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) h
    · exact ⟨t, hbint t ht h, rfl⟩
    · simp only [hb', conj_im] at h
      linarith [hbim t ht]
  have hΓreal : ∀ r : ℝ, (r : ℂ) ∈ Γ → r = x ∨ r = y := by
    rintro r (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · have : (b t).im = 0 := by rw [h]; simp
      rcases hbint' t ht this with h' | h'
      · exact Or.inl (by exact_mod_cast h.symm.trans h')
      · exact Or.inr (by exact_mod_cast h.symm.trans h')
    · have : (b t).im = 0 := by
        have h2 := congrArg Complex.im h
        simp only [hb', conj_im, ofReal_im] at h2
        linarith
      have h3 : b t = r := by
        have h2 := congrArg conj h
        simpa [hb'] using h2
      rcases hbint' t ht this with h' | h'
      · exact Or.inl (by exact_mod_cast h3.symm.trans h')
      · exact Or.inr (by exact_mod_cast h3.symm.trans h')
  -- the two sides are conjugation invariant
  have hIn : ∀ w ∈ jordanIn Γ, conj w ∈ jordanIn Γ := by
    intro w hw
    have hcw : conj w ∈ Γᶜ := fun h => hw.1 (by simpa using hΓconj _ h)
    refine ⟨hcw, ?_⟩
    have hsub : connectedComponentIn Γᶜ (conj w) ⊆ conj '' connectedComponentIn Γᶜ w := by
      have h2 : conj '' connectedComponentIn Γᶜ (conj w) ⊆ connectedComponentIn Γᶜ w := by
        refine (isPreconnected_connectedComponentIn.image _
          Complex.continuous_conj.continuousOn).subset_connectedComponentIn
          ⟨conj w, mem_connectedComponentIn hcw, by simp⟩ ?_
        rintro _ ⟨v, hv, rfl⟩ h
        exact connectedComponentIn_subset _ _ hv (by simpa using hΓconj _ h)
      intro v hv
      exact ⟨conj v, h2 ⟨v, hv, rfl⟩, by simp⟩
    obtain ⟨C, hC⟩ := hw.2.exists_norm_le
    refine (isBounded_iff_forall_norm_le.2 ⟨C, fun v hv => ?_⟩)
    obtain ⟨u, hu, rfl⟩ := hsub hv
    rw [norm_conj]
    exact hC u hu
  have hOut : ∀ w ∈ jordanOut Γ, conj w ∈ jordanOut Γ := by
    intro w hw
    have hcw : conj w ∉ Γ := fun h => hw.1 (by simpa using hΓconj _ h)
    refine mem_jordanOut_of_not_mem_jordanIn hcw fun h => ?_
    have := hIn _ h
    rw [conj_conj] at this
    exact hw.2 this.2
  have hdisj : ∀ (J : Set ℂ) (w : ℂ), w ∈ jordanIn J → w ∈ jordanOut J → False :=
    fun J w h h' => h'.2 h.2
  -- the segment between the ends is inside
  set a := min x y with ha
  set c := max x y with hc
  have hac : a < c := min_lt_max.2 hxy
  have hxa : a ≤ x ∧ x ≤ c := ⟨min_le_left _ _, le_max_left _ _⟩
  have hya : a ≤ y ∧ y ≤ c := ⟨min_le_right _ _, le_max_right _ _⟩
  have hofReal : ∀ s : Set ℝ, IsPreconnected s → (∀ r ∈ s, r ≠ x ∧ r ≠ y) →
      IsPreconnected (((↑) : ℝ → ℂ) '' s) ∧ ((↑) : ℝ → ℂ) '' s ⊆ Γᶜ := by
    intro s hs hne
    refine ⟨hs.image _ Complex.continuous_ofReal.continuousOn, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ h
    rcases hΓreal r h with h' | h'
    · exact (hne r hr).1 h'
    · exact (hne r hr).2 h'
  have hray : ∀ s : Set ℝ, IsPreconnected s → (∀ r ∈ s, r ≠ x ∧ r ≠ y) → (∀ C : ℝ, ∃ r ∈ s, C < |r|) →
      ((↑) : ℝ → ℂ) '' s ⊆ jordanOut Γ := by
    intro s hs hne hub
    obtain ⟨h1, h2⟩ := hofReal s hs hne
    refine subset_jordanOut_of_not_isBounded h1 h2 fun hbd => ?_
    obtain ⟨C, hC⟩ := hbd.exists_norm_le
    obtain ⟨r, hr, hrC⟩ := hub C
    have := hC _ ⟨r, hr, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hseg : ((↑) : ℝ → ℂ) '' Ioo a c ⊆ jordanIn Γ := by
    have h1 := hofReal (Ioo a c) isPreconnected_Ioo fun r hr =>
      ⟨fun e => by rcases hr with ⟨h, h'⟩; subst e
                   rcases le_total r y with g | g
                   · exact h.ne (by rw [ha, min_eq_left g])
                   · exact h'.ne (by rw [hc, max_eq_left g]),
        fun e => by rcases hr with ⟨h, h'⟩; subst e
                    rcases le_total r x with g | g
                    · exact h.ne (by rw [ha, min_eq_right g])
                    · exact h'.ne (by rw [hc, max_eq_right g])⟩
    obtain ⟨w₀, hw₀⟩ := (InteractingSLE.WangWu.JordanSides hΓ).2.2.2.1
    have hpre : IsPreconnected (jordanIn Γ) := InteractingSLE.WangWu.isPreconnected_jordanIn hΓ
    have him := (hpre.image _ Complex.continuous_im.continuousOn).ordConnected.uIcc_subset
      ⟨w₀, hw₀, rfl⟩ ⟨conj w₀, hIn _ hw₀, rfl⟩
    have h00 : (0 : ℝ) ∈ uIcc w₀.im (conj w₀).im := by
      rw [conj_im, mem_uIcc]
      rcases le_total 0 w₀.im with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    obtain ⟨z, hz, hz0⟩ := him h00
    have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz0])
    have hzIn : (z.re : ℂ) ∈ jordanIn Γ := by rw [hzr]; exact hz
    have hzx : z.re ≠ x := fun e => hzIn.1 (by
      rw [e, ← hb.2.2.1]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    have hzy : z.re ≠ y := fun e => hzIn.1 (by
      rw [e, ← hb.2.2.2]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hzmem : z.re ∈ Ioo a c := by
      constructor
      · by_contra hcon
        have hlt : z.re < a := lt_of_le_of_ne (not_lt.1 hcon) fun e => by
          rcases min_choice x y with g | g
          · exact hzx (e.trans (ha.trans g))
          · exact hzy (e.trans (ha.trans g))
        refine hdisj Γ _ hzIn (hray (Iio a) isPreconnected_Iio (fun r hr => ?_) (fun C => ?_)
          ⟨z.re, hlt, rfl⟩)
        · have hr' : r < a := hr
          exact ⟨(hr'.trans_le hxa.1).ne, (hr'.trans_le hya.1).ne⟩
        · refine ⟨min (a - 1) (-(|C| + 1)), show _ < a from (min_le_left _ _).trans_lt (sub_one_lt a), ?_⟩
          have h2 := min_le_right (a - 1) (-(|C| + 1))
          have h3 := neg_le_abs (min (a - 1) (-(|C| + 1)))
          linarith [le_abs_self C]
      · by_contra hcon
        have hlt : c < z.re := lt_of_le_of_ne (not_lt.1 hcon) fun e => by
          rcases max_choice x y with g | g
          · exact hzx (e.symm.trans (hc.trans g))
          · exact hzy (e.symm.trans (hc.trans g))
        refine hdisj Γ _ hzIn (hray (Ioi c) isPreconnected_Ioi (fun r hr => ?_) (fun C => ?_)
          ⟨z.re, hlt, rfl⟩)
        · have hr' : c < r := hr
          exact ⟨(hxa.2.trans_lt hr').ne', (hya.2.trans_lt hr').ne'⟩
        · refine ⟨max (c + 1) (|C| + 1), show c < _ from (lt_add_one c).trans_le (le_max_left _ _), ?_⟩
          have h2 := le_max_right (c + 1) (|C| + 1)
          have h3 := le_abs_self (max (c + 1) (|C| + 1))
          linarith [le_abs_self C]
    rcases subset_jordanIn_or_subset_jordanOut hΓ h1.1 h1.2 with h | h
    · exact h
    · exact (hdisj Γ _ hzIn (h ⟨z.re, hzmem, rfl⟩)).elim
  have hIno : IsOpen (jordanIn Γ) := InteractingSLE.WangWu.isOpen_jordanIn hΓ
  -- it is enough that the pocket is deep
  suffices hdeep : ∀ p ∈ jordanIn Γ, p ∈ H → ‖f p‖ < ρ by
    intro r hr
    have hsub : ((↑) : ℝ → ℂ) '' Ioo a c ⊆ closure {p : ℂ | 0 < p.im ∧ ‖f p‖ < ρ} := by
      intro z hz
      have hzH : z ∈ closure H := by
        obtain ⟨s, -, rfl⟩ := hz
        rw [hH, Complex.closure_setOfPred_lt_im]
        simp
      refine closure_mono ?_ (hIno.inter_closure ⟨hseg hz, hzH⟩)
      rintro p ⟨hp, hpH⟩
      exact ⟨hpH, hdeep p hp hpH⟩
    have hr' : r ∈ closure (Ioo a c) := by
      rw [closure_Ioo hac.ne]
      exact hr
    have h2 := image_closure_subset_closure_image (s := Ioo a c) Complex.continuous_ofReal
      ⟨r, hr', rfl⟩
    exact closure_minimal hsub isClosed_closure h2
  intro p hp hpH
  by_contra hpρ
  rw [not_lt] at hpρ
  -- a far shallow point outside the crosscut
  have hΓc : IsCompact Γ :=
    (isCompact_Icc.image_of_continuousOn hb.1).union (isCompact_Icc.image_of_continuousOn hb'a.1)
  obtain ⟨M, hM⟩ := hΓc.isBounded.exists_norm_le
  obtain ⟨q, hqH, hqM, hqρ⟩ := hfar (max M 0)
  have hqOut : q ∈ jordanOut Γ :=
    far_mem_jordanOut hΓ (le_max_right M 0) (fun z hz => (hM z hz).trans (le_max_left _ _)) hqM
  -- Schoenflies at the middle of the crosscut
  obtain ⟨h, hsph, hball, hext, -⟩ := InteractingSLE.schoenflies_plane hΓ hp.1 hp.2
  have hcc : connectedComponentIn Γᶜ p = jordanIn Γ := connectedComponentIn_eq_jordanIn hΓ hp
  rw [hcc] at hball hext
  have hout : Γᶜ \ jordanIn Γ = jordanOut Γ := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact mem_jordanOut_of_not_mem_jordanIn h1 h2
    · exact fun hz => ⟨hz.1, fun h' => hdisj Γ z h' hz⟩
  rw [hout] at hext
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set mt := b (1 / 2) with hmt
  have hmtH : mt ∈ H := hbH _ hhalf
  have hmtΓ : mt ∈ Γ := Or.inl ⟨1 / 2, Ioo_subset_Icc_self hhalf, rfl⟩
  set z₀ := h.symm mt with hz₀def
  have hz₀m : h z₀ = mt := h.apply_symm_apply _
  have hz₀ : ‖z₀‖ = 1 := by
    rw [← hsph] at hmtΓ
    obtain ⟨z, hz, e⟩ := hmtΓ
    rw [hz₀def, ← e, h.symm_apply_apply]
    simpa using hz
  set m := β (1 / 2) with hm
  have hmf : m = f mt := hβf _ hhalf
  have hβimg : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∈ f '' H := fun t ht =>
    ⟨b t, hbH t ht, (hβf t ht).symm⟩
  have hmK : m ∉ K := fun h' => disjoint_left.1 hKf h' (hβimg _ hhalf)
  set d := infDist m K / 2 with hd
  have hd0 : 0 < d := half_pos ((hK.isClosed.notMem_iff_infDist_pos ⟨_, h0⟩).1 hmK)
  set ends := b '' (Icc 0 (1 / 4) ∪ Icc (3 / 4) 1) with hends
  have hsub14 : Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 ⊆ Icc 0 1 :=
    union_subset (Icc_subset_Icc_right (by norm_num)) (Icc_subset_Icc_left (by norm_num))
  have hendsc : IsCompact ends :=
    (isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hb.1.mono hsub14)
  set W := (H ∩ f ⁻¹' ball m d) \ ends with hW
  have hWo : IsOpen W := (hfc.isOpen_inter_preimage hHo isOpen_ball).sdiff hendsc.isClosed
  have hmtW : mt ∈ W := by
    refine ⟨⟨hmtH, by show f mt ∈ ball m d; rw [← hmf]; exact mem_ball_self hd0⟩, ?_⟩
    rintro ⟨t, ht, e⟩
    have := hb.2.1 (hsub14 ht) (Ioo_subset_Icc_self hhalf) e
    rcases ht with ht | ht
    · linarith [ht.2]
    · linarith [ht.1]
  obtain ⟨δ₀, hδ₀, hδW⟩ := Metric.isOpen_iff.1 (hWo.preimage h.continuous) z₀
    (by show h z₀ ∈ W; rw [hz₀m]; exact hmtW)
  set δ := min δ₀ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hVW : h '' ball z₀ δ ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hδW (ball_subset_ball (min_le_left _ _) hz)
  set SD := h '' (ball 0 1 ∩ ball z₀ δ) with hSD
  set SE := h '' ({z : ℂ | 1 < ‖z‖} ∩ ball z₀ δ) with hSE
  have hSDc : IsPreconnected SD :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ h.continuous.continuousOn
  have hSEc : IsPreconnected SE :=
    (ext_cap_preconnected hz₀ hδ hδ1).image _ h.continuous.continuousOn
  have hSDIn : SD ⊆ jordanIn Γ := by rw [← hball]; exact image_mono inter_subset_left
  have hSEOut : SE ⊆ jordanOut Γ := by rw [← hext]; exact image_mono inter_subset_left
  have hSDW : SD ⊆ W := (image_mono inter_subset_right).trans hVW
  have hSEW : SE ⊆ W := (image_mono inter_subset_right).trans hVW
  have hrad : ∀ s : ℝ, 0 ≤ s → ‖(s : ℂ) * z₀‖ = s := fun s hs => by
    rw [norm_mul, hz₀, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
  have hnear : ∀ s : ℝ, |s - 1| < δ → (s : ℂ) * z₀ ∈ ball z₀ δ := fun s hs => by
    have : (s : ℂ) * z₀ - z₀ = ((s - 1 : ℝ) : ℂ) * z₀ := by push_cast; ring
    rw [mem_ball, dist_eq_norm, this, norm_mul, hz₀, mul_one, Complex.norm_real]
    exact hs
  set d1 := h (((1 - δ / 2 : ℝ) : ℂ) * z₀) with hd1
  set e1 := h (((1 + δ / 2 : ℝ) : ℂ) * z₀) with he1
  have hd1S : d1 ∈ SD := by
    refine ⟨_, ⟨?_, hnear _ ?_⟩, rfl⟩
    · rw [mem_ball, dist_zero_right, hrad _ (by linarith)]
      linarith
    · rw [abs_lt]; constructor <;> linarith
  have he1S : e1 ∈ SE := by
    refine ⟨_, ⟨?_, hnear _ ?_⟩, rfl⟩
    · show 1 < ‖_‖
      rw [hrad _ (by linarith)]
      linarith
    · rw [abs_lt]; constructor <;> linarith
  obtain ⟨TD, hTDk, hTDc, hTDs, hd1T, hpT⟩ := upper_join hIno
    (InteractingSLE.WangWu.isPreconnected_jordanIn hΓ) hIn (hSDIn hd1S) hp (hSDW hd1S).1.1 hpH
  obtain ⟨TE, hTEk, hTEc, hTEs, he1T, hqT⟩ := upper_join (InteractingSLE.WangWu.isOpen_jordanOut hΓ)
    (InteractingSLE.WangWu.isPreconnected_jordanOut hΓ) hOut (hSEOut he1S) hqOut (hSEW he1S).1.1 hqH
  -- the neighbourhood of the continuum
  set F := f '' TD ∪ f '' TE ∪ β '' Icc (1 / 4) (3 / 4) with hF
  have hTDH : TD ⊆ H := fun z hz => (hTDs hz).2
  have hTEH : TE ⊆ H := fun z hz => (hTEs hz).2
  have hmid : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 := fun t ht =>
    ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hFc : IsCompact F :=
    ((hTDk.image_of_continuousOn (hfc.mono hTDH)).union
      (hTEk.image_of_continuousOn (hfc.mono hTEH))).union
      (isCompact_Icc.image_of_continuousOn (hβc.mono (hmid.trans Ioo_subset_Icc_self)))
  have hFimg : F ⊆ f '' H := by
    rintro _ ((hz | hz) | ⟨t, ht, rfl⟩)
    · exact image_mono hTDH hz
    · exact image_mono hTEH hz
    · exact hβimg t (hmid ht)
  obtain ⟨ε₀, hε₀, hsep⟩ := (hKf.mono_right hFimg).exists_thickenings hK hFc.isClosed
  set ε := min ε₀ (min d ((ρ - ρ₀) / 2)) with hεdef
  have hε : 0 < ε := lt_min hε₀ (lt_min hd0 (by linarith))
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ (ρ - ρ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set N := thickening ε K with hN
  have hNF : Disjoint N F :=
    hsep.mono (thickening_mono (min_le_left _ _) _) (self_subset_thickening hε₀ _)
  have hKN : K ⊆ N := self_subset_thickening hε _
  have hNρ : ∀ z ∈ N, ‖z‖ ≤ ρ₀ + ε := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    rw [dist_eq_norm] at hzk
    have := norm_le_norm_add_norm_sub' z k
    linarith [hKρ k hk]
  have hNm : Disjoint N (ball m d) := by
    rw [disjoint_left]
    intro z hz hzm
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    have h1' := infDist_le_dist_of_mem (x := m) hk
    have h2 := dist_triangle m z k
    rw [mem_ball'] at hzm
    have h3 : infDist m K = 2 * d := by rw [hd]; ring
    linarith
  have hNc : IsPreconnected N := by
    refine isPreconnected_of_forall (β 0) fun z hz => ?_
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    refine ⟨K ∪ ball k ε, union_subset hKN fun w hw => mem_thickening_iff.2 ⟨k, hk, hw⟩,
      Or.inl h0, Or.inr hzk, ?_⟩
    exact IsPreconnected.union k hk (mem_ball_self hε) hKc (convex_ball _ _).isPreconnected
  -- a Jordan curve made of the middle of `β` and, at most, an arc near the continuum
  have hβinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β s = β t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    have hendK : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → β t ∈ K := by
      rintro t - (rfl | rfl)
      exacts [h0, h1]
    have hcases : ∀ t ∈ Icc (0 : ℝ) 1, (t = 0 ∨ t = 1) ∨ t ∈ Ioo (0 : ℝ) 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h' | h'
      · exact Or.inl (Or.inl h'.symm)
      rcases eq_or_lt_of_le ht.2 with h'' | h''
      · exact Or.inl (Or.inr h'')
      exact Or.inr ⟨h', h''⟩
    intro s hs t ht e
    rcases hcases s hs with hs' | hs' <;> rcases hcases t ht with ht' | ht'
    · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp
    · exact absurd (hβimg t ht') fun h' => disjoint_left.1 hKf (e ▸ hendK s hs hs') h'
    · exact absurd (hβimg s hs') fun h' => disjoint_left.1 hKf (e.symm ▸ hendK t ht ht') h'
    · left
      rw [hβf s hs', hβf t ht'] at e
      exact hb.2.1 (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht')
        (hfi (hbH s hs') (hbH t ht') e)
  obtain ⟨J, hJ, hJsub, hJmid⟩ : ∃ J : Set ℂ, IsJordanCurve J ∧ J ⊆ β '' Icc 0 1 ∪ N ∧
      β '' Icc (1 / 4) (3 / 4) ⊆ J := by
    by_cases h01 : β 0 = β 1
    · have hu1 : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le (by norm_num)
      have hu2 : uIcc (1 : ℝ) (1 / 2) = Icc (1 / 2) 1 := uIcc_of_ge (by norm_num)
      have s1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
      have s2 : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
      have i1 : InjOn β (Icc 0 (1 / 2)) := by
        intro s hs t ht e
        rcases hβinj s (s1 hs) t (s1 ht) e with h' | ⟨-, h'⟩ | ⟨h', -⟩
        · exact h'
        · linarith [ht.2]
        · linarith [hs.2]
      have i2 : InjOn β (Icc (1 / 2) 1) := by
        intro s hs t ht e
        rcases hβinj s (s2 hs) t (s2 ht) e with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · exact h'
        · linarith [hs.1]
        · linarith [ht.1]
      obtain ⟨A1, E1⟩ := piece_arc (g := β) (p := 0) (q := 1 / 2) (by norm_num)
        (by rw [hu1]; exact hβc.mono s1) (by rw [hu1]; exact i1)
      obtain ⟨A2, E2⟩ := piece_arc (g := β) (p := 1) (q := 1 / 2) (by norm_num)
        (by rw [hu2]; exact hβc.mono s2) (by rw [hu2]; exact i2)
      rw [hu1] at E1
      rw [hu2] at E2
      rw [← h01] at A2
      have hun : β '' Icc 0 (1 / 2) ∪ β '' Icc (1 / 2) 1 = β '' Icc 0 1 := by
        rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      refine ⟨_, isJordanCurve_arc_union A1 A2 ?_, ?_, ?_⟩
      · rw [E1, E2]
        rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩
        rcases hβinj s (s1 hs) t (s2 ht) e.symm with h' | ⟨h', -⟩ | ⟨h', -⟩
        · right
          have : s = 1 / 2 := le_antisymm hs.2 (h' ▸ ht.1)
          rw [this]; rfl
        · left; rw [h']
        · linarith [hs.2]
      · rw [E1, E2, hun]
        exact subset_union_left
      · rw [E1, E2, hun]
        exact image_mono (hmid.trans Ioo_subset_Icc_self)
    · have hβI : InjOn β (Icc 0 1) := by
        intro s hs t ht e
        rcases hβinj s hs t ht e with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h'
        · exact absurd e h01
        · exact absurd e.symm h01
      obtain ⟨σ, hσ, hσN⟩ := IGBlueprint.Lib.N27_3.exists_arc_in_open isOpen_thickening hNc
        (hKN h0) (hKN h1) h01
      have s14 : Icc (0 : ℝ) (1 / 4) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
      have s34 : Icc (3 / 4 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
      set A := Icc (0 : ℝ) 1 ∩ σ ⁻¹' (β '' Icc 0 (1 / 4)) with hA
      have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
        (hσ.1.preimage_isClosed_of_isClosed isClosed_Icc
          (isCompact_Icc.image_of_continuousOn (hβc.mono s14)).isClosed) inter_subset_left
      have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, by norm_num⟩, hσ.2.2.1.symm⟩
      set a₁ := sSup A with ha₁
      have ha₁A : a₁ ∈ A := hAc.sSup_mem ⟨0, hA0⟩
      set B := Icc a₁ 1 ∩ σ ⁻¹' (β '' Icc (3 / 4) 1) with hB
      have hBsub : Icc a₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ha₁A.1.1
      have hBc : IsCompact B := isCompact_Icc.of_isClosed_subset
        ((hσ.1.mono hBsub).preimage_isClosed_of_isClosed isClosed_Icc
          (isCompact_Icc.image_of_continuousOn (hβc.mono s34)).isClosed) inter_subset_left
      have hB1 : (1 : ℝ) ∈ B := ⟨⟨ha₁A.1.2, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, hσ.2.2.2.symm⟩
      set a₂ := sInf B with ha₂
      have ha₂B : a₂ ∈ B := hBc.sInf_mem ⟨1, hB1⟩
      obtain ⟨ta, hta, ea⟩ := ha₁A.2
      obtain ⟨tb, htb, eb⟩ := ha₂B.2
      have hab : ta < tb := lt_of_le_of_lt hta.2 (lt_of_lt_of_le (by norm_num) htb.1)
      have hβab : β ta ≠ β tb := fun e => hab.ne (hβI (s14 hta) (s34 htb) e)
      have h12 : a₁ < a₂ := lt_of_le_of_ne ha₂B.1.1 fun e => hβab (by rw [ea, eb, e])
      have h12s : Icc a₁ a₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha₁A.1.1 ha₂B.1.2
      have htab : Icc ta tb ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (s14 hta).1 (s34 htb).2
      obtain ⟨A1, E1⟩ := piece_arc (g := σ) h12.ne
        (by rw [uIcc_of_le h12.le]; exact hσ.1.mono h12s)
        (by rw [uIcc_of_le h12.le]; exact hσ.2.1.mono h12s)
      obtain ⟨A2, E2⟩ := piece_arc (g := β) hab.ne
        (by rw [uIcc_of_le hab.le]; exact hβc.mono htab)
        (by rw [uIcc_of_le hab.le]; exact hβI.mono htab)
      rw [uIcc_of_le h12.le] at E1
      rw [uIcc_of_le hab.le] at E2
      rw [← ea, ← eb] at A1
      refine ⟨_, isJordanCurve_arc_union A1 A2 ?_, ?_, ?_⟩
      · rw [E1, E2]
        rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩
        have hsN : σ s ∈ N := hσN ⟨s, h12s hs, rfl⟩
        rcases lt_or_ge t (1 / 4) with h' | h'
        · have hsA : s ∈ A := ⟨h12s hs, t, ⟨(htab ht).1, h'.le⟩, e⟩
          have : s = a₁ := le_antisymm (le_csSup hAc.bddAbove hsA) hs.1
          left; rw [this, ea]
        rcases le_or_gt t (3 / 4) with h'' | h''
        · exact absurd (show β t ∈ F from Or.inr ⟨t, ⟨h', h''⟩, rfl⟩)
            (disjoint_left.1 hNF (e ▸ hsN))
        · have hsB : s ∈ B := ⟨⟨hs.1, (h12s hs).2⟩, t, ⟨h''.le, (htab ht).2⟩, e⟩
          have : s = a₂ := le_antisymm hs.2 (csInf_le hBc.bddBelow hsB)
          right; rw [this, eb]; rfl
      · rw [E1, E2]
        exact union_subset (fun z hz => Or.inr (hσN (image_mono h12s hz)))
          ((image_mono htab).trans subset_union_left)
      · rw [E2]
        exact (image_mono (Icc_subset_Icc hta.2 htb.1)).trans subset_union_right
  set ρ₁ := ρ₀ + ε with hρ₁
  have hρ₀0 : 0 ≤ ρ₀ := (norm_nonneg _).trans (hKρ _ h0)
  have hJρ : ∀ z ∈ J, ‖z‖ ≤ ρ₁ := by
    intro z hz
    rcases hJsub hz with ⟨t, ht, rfl⟩ | hz'
    · linarith [hβρ t ht]
    · exact hNρ z hz'
  have hρ₁ρ : ρ₁ < ρ := by linarith
  have hside : ∀ X : Set ℂ, IsPreconnected X → X ⊆ H → Disjoint X Γ → Disjoint (f '' X) N →
      (∃ w ∈ X, ρ ≤ ‖f w‖) → f '' X ⊆ jordanOut J := by
    rintro X hXc hXH hXΓ hXN ⟨w, hw, hwρ⟩
    have hXJ : f '' X ⊆ Jᶜ := by
      rintro _ ⟨v, hv, rfl⟩ hvJ
      rcases hJsub hvJ with ⟨t, ht, e⟩ | hvN
      · have hfv : f v ∈ f '' H := ⟨v, hXH hv, rfl⟩
        have htI : t ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne ht.1 fun e0 => ?_, lt_of_le_of_ne ht.2 fun e1 => ?_⟩
          · rw [← e0] at e
            exact disjoint_left.1 hKf (e ▸ h0) hfv
          · rw [e1] at e
            exact disjoint_left.1 hKf (e ▸ h1) hfv
        rw [hβf t htI] at e
        have := hfi (hbH t htI) (hXH hv) e
        exact disjoint_left.1 hXΓ hv (this ▸ Or.inl ⟨t, ht, rfl⟩)
      · exact disjoint_left.1 hXN ⟨v, hv, rfl⟩ hvN
    rcases subset_jordanIn_or_subset_jordanOut hJ (hXc.image _ (hfc.mono hXH)) hXJ with h' | h'
    · have hfar' : f w ∈ jordanOut J :=
        far_mem_jordanOut hJ (show 0 ≤ ρ₁ by positivity) hJρ (hρ₁ρ.trans_le hwρ)
      exact (hdisj J _ (h' ⟨w, hw, rfl⟩) hfar').elim
    · exact h'
  have hXD : f '' (SD ∪ TD) ⊆ jordanOut J := by
    refine hside _ (IsPreconnected.union d1 hd1S hd1T hSDc hTDc)
      (union_subset (fun z hz => (hSDW hz).1.1) hTDH) ?_ ?_ ⟨p, Or.inr hpT, hpρ⟩
    · exact disjoint_left.2 fun z hz => (union_subset hSDIn (fun w hw => (hTDs hw).1) hz).1
    · rw [image_union, disjoint_union_left]
      refine ⟨hNm.symm.mono_left ?_, hNF.symm.mono_left (subset_union_left.trans subset_union_left)⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (hSDW hv).1.2
  have hXE : f '' (SE ∪ TE) ⊆ jordanOut J := by
    refine hside _ (IsPreconnected.union e1 he1S he1T hSEc hTEc)
      (union_subset (fun z hz => (hSEW hz).1.1) hTEH) ?_ ?_ ⟨q, Or.inr hqT, hqρ⟩
    · exact disjoint_left.2 fun z hz => (union_subset hSEOut (fun w hw => (hTEs hw).1) hz).1
    · rw [image_union, disjoint_union_left]
      refine ⟨hNm.symm.mono_left ?_,
        hNF.symm.mono_left (subset_union_right.trans subset_union_left)⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (hSEW hv).1.2
  -- the middle of `β` is on the curve, so the image of the small disc meets the inside
  have hmJ : m ∈ J := hJmid ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmcl : m ∈ closure (jordanIn J) := by
    refine frontier_subset_closure ?_
    rw [InteractingSLE.WangWu.frontier_jordanIn hJ]
    exact hmJ
  have hVo : IsOpen (f '' (h '' ball z₀ δ)) :=
    hfo _ (fun z hz => (hVW hz).1.1) (h.isOpenMap _ isOpen_ball)
  have hmV : m ∈ f '' (h '' ball z₀ δ) := ⟨mt, ⟨z₀, mem_ball_self hδ, hz₀m⟩, hmf.symm⟩
  obtain ⟨z, ⟨w, ⟨ζ, hζ, rfl⟩, rfl⟩, hzIn⟩ := mem_closure_iff.1 hmcl _ hVo hmV
  have hwW : h ζ ∈ W := hVW ⟨ζ, hζ, rfl⟩
  rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
  · exact hdisj J _ hzIn (hXD ⟨h ζ, Or.inl ⟨ζ, ⟨by simpa using hlt, hζ⟩, rfl⟩, rfl⟩)
  · have hwΓ : h ζ ∈ Γ := by
      rw [← hsph]
      exact ⟨ζ, by simpa using heq, rfl⟩
    obtain ⟨t, ht, e⟩ := hΓup _ hwΓ hwW.1.1
    have htmid : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      by_contra hcon
      apply hwW.2
      refine ⟨t, ?_, e⟩
      rcases lt_or_ge t (1 / 4) with h' | h'
      · exact Or.inl ⟨ht.1.le, h'.le⟩
      · rcases lt_or_ge (3 / 4) t with h'' | h''
        · exact Or.inr ⟨h''.le, ht.2.le⟩
        · exact absurd ⟨h', h''⟩ hcon
    refine hzIn.1 (hJmid ⟨t, htmid, ?_⟩)
    rw [hβf t ht, e]
  · exact hdisj J _ hzIn (hXE ⟨h ζ, Or.inl ⟨ζ, ⟨hgt, hζ⟩, rfl⟩, rfl⟩)

end IGBlueprint.Lib.N11_4
