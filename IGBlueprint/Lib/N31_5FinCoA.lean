import IGBlueprint.Lib.N31_5FinDefs

/-!
# Node 31.5, step `Common`: two fields in one chart

`field_diff`: two fields are read through one conformal map `f` of the half-plane, with two arguments which differ by the
constant `K`. If the difference of the fields is the constant `y` on the image of a half disc at the origin, the
boundary values differ by `y - σ * K`. `arg_const`: two arguments of the divided differences of one map on a half disc
differ by a constant, also at the real points and on the diagonal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin.Com

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bank FlatAt shd half_shd half_sub shd_sub real_shd argOf_diff)
open IGBlueprint.Lib.N27_5FinHR (Val)
open IGBlueprint.Lib.N29_1 (connected_turn_constant argOf_product)

theorem field_diff {U U' : Window} {h : Fld U} {h' : Fld U'} {f : ℂ → ℂ} {τ τ' : ℂ → ℝ} {S : Set ℂ}
    {y v v' K σ ε : ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H (points (U ⊓ U')))
    (hc : ContinuousOn τ H) (hτ : ∀ u ∈ H, τ' u = τ u - K) (hε : 0 < ε) (hS : ∀ u ∈ H ∩ ball 0 ε, f u ∈ S)
    (hy : Represents (restrictField (U ⊓ U') h - restrictField (U ⊓ U') h') S fun _ => y)
    (h1 : Val (coordField hWin f τ σ h) v) (h2 : Val (coordField hWin f τ' σ h') v') : v = v' + (y - σ * K) := by
  have hc' : ContinuousOn τ' H := (hc.sub continuousOn_const).congr hτ
  have k1 : ContinuousOn (fun z => -σ * τ z) (points hWin) := continuousOn_const.mul hc
  have k2 : ContinuousOn (fun z => -σ * τ' z) (points hWin) := continuousOn_const.mul hc'
  refine h1.unique (h2.congr hε fun φ hφ => ?_)
  rw [← N27_1Fin.coord_cut (A := hWin) (inf_le_left : U ⊓ U' ≤ U) σ hd hi hm hc h,
    ← N27_1Fin.coord_cut (A := hWin) (inf_le_right : U ⊓ U' ≤ U') σ hd hi hm hc' h']
  obtain ⟨ψ, hp, hs⟩ := N21_2Fin.exists_push (V := hWin) (U := U ⊓ U') hd hi hm φ
  have e1 := hp.apply hd hi hm k1 (restrictField (U ⊓ U') h)
  have e2 := hp.apply hd hi hm k2 (restrictField (U ⊓ U') h')
  have e3 : restrictField (U ⊓ U') h ψ - restrictField (U ⊓ U') h' ψ = y * ∫ z, φ z := by
    have h3 := hy ψ (hs.trans (by rintro _ ⟨u, hu, rfl⟩; exact hS u (hφ hu)))
    have h4 := hp.integral hd hi hm fun _ => y
    rw [← integral_const_mul, ← h4]
    exact h3
  have i1 := N4_6FieldCompose.integrable_mul_test (U := hWin) k1 φ
  have i2 := N4_6FieldCompose.integrable_mul_test (U := hWin) k2 φ
  have e4 : (∫ z, -σ * τ z * φ z) - ∫ z, -σ * τ' z * φ z = -(σ * K) * ∫ z, φ z := by
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ H
    · show -σ * τ z * φ z - -σ * τ' z * φ z = _
      rw [hτ z hz]; ring
    · show -σ * τ z * φ z - -σ * τ' z * φ z = _
      have h0 : φ z = 0 := φ.zero_on_compl hz
      beta_reduce
      rw [h0]; ring
  show pullAdd hWin f (fun z => -σ * τ z) (restrictField (U ⊓ U') h) φ =
    pullAdd hWin f (fun z => -σ * τ' z) (restrictField (U ⊓ U') h') φ + _
  rw [e1, e2]
  linear_combination e3 + e4

/-! ### The argument of the divided differences through a flat map -/

open IGBlueprint.Lib.N4_2 (dd continuousOn_dd)

/-- The pairs of points of the half disc, without the real diagonal. -/
def Pr (δ : ℝ) : Set (ℂ × ℂ) := {p | p.1 ∈ shd δ ∧ p.2 ∈ shd δ ∧ (p.1 = p.2 → 0 < p.1.im)}

theorem shd_ball {δ : ℝ} {u : ℂ} (h : u ∈ shd δ) : u ∈ ball ((0 : ℝ) : ℂ) δ := by
  rw [Complex.ofReal_zero]; exact mem_ball_zero_iff.2 h.2

theorem shd_closure {δ : ℝ} : shd δ ⊆ closure (halfDisk δ) := by
  intro u hu
  have h1 : Tendsto (fun t : ℝ => u + t * Complex.I) (𝓝[>] 0) (𝓝 u) := by
    have h2 : Continuous fun t : ℝ => u + t * Complex.I := by fun_prop
    have h3 := h2.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1 (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu.2)), self_mem_nhdsWithin] with t h3 h4
  refine ⟨?_, h3⟩
  show 0 < (u + t * Complex.I).im
  have h5 : (0 : ℝ) < t := h4
  have := hu.1
  simp; linarith

theorem pr_connected (δ : ℝ) : IsPreconnected (Pr δ) := by
  have h1 : Convex ℝ (halfDisk δ) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  refine (h1.prod h1).isPreconnected.subset_closure ?_ ?_
  · rintro p ⟨h2, h3⟩
    exact ⟨half_shd h2, half_shd h3, fun _ => h2.1⟩
  · rw [closure_prod_eq]
    exact fun p hp => ⟨shd_closure hp.1, shd_closure hp.2.1⟩

/-- The value of the map `g` on a pair. -/
def dq (g : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := if p.1 = p.2 then deriv g p.1 else (g p.2 - g p.1) / (p.2 - p.1)

section Side

variable {d : Side} {e : PlaneRay} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {q s r δ : ℝ} {φ G : ℂ → ℂ} {A : ℂ → ℂ → ℝ}
  {T : ℝ → ℝ}

theorem flat_shd (hG : FlatAt G 0 δ) (hm : MapsTo G (ball 0 δ) (ball 0 r)) : MapsTo G (shd δ) (shd r) := by
  intro u hu
  have h1 := shd_ball hu
  refine ⟨?_, mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 hu.2))⟩
  rcases hu.1.eq_or_lt with h | h
  · exact (hG.real u h1 h.symm).ge
  · exact (hG.up u h1 h).le

theorem flat_half (hG : FlatAt G 0 δ) (hm : MapsTo G (ball 0 δ) (ball 0 r)) :
    MapsTo G (halfDisk δ) (halfDisk r) := fun u hu =>
  ⟨hG.up u (shd_ball (half_shd hu)) hu.1, hm hu.2⟩

theorem side_arg (hB : Bank d e F L q s r φ A T) (hG : FlatAt G 0 δ) (hm : MapsTo G (ball 0 δ) (ball 0 r))
    (hp : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, 0 < (dd G u v).re) :
    ContinuousOn (fun p : ℂ × ℂ => A (G p.1) (G p.2) + (dd G p.1 p.2).arg) (Pr δ) ∧
      ∀ p ∈ Pr δ, ArgOf (A (G p.1) (G p.2) + (dd G p.1 p.2).arg) (dq (fun u => φ (G u)) p) := by
  have hs := flat_shd hG hm
  have hd : DifferentiableOn ℂ G (ball 0 δ) := by
    have := hG.diff
    rwa [Complex.ofReal_zero] at this
  have hinj : InjOn G (ball 0 δ) := by
    have := hG.inj
    rwa [Complex.ofReal_zero] at this
  have hb : ∀ {u}, u ∈ shd δ → u ∈ ball (0 : ℂ) δ := fun h => mem_ball_zero_iff.2 h.2
  have hGc : ContinuousOn (fun p : ℂ × ℂ => (G p.1, G p.2)) (Pr δ) :=
    (hd.continuousOn.comp continuousOn_fst fun p h => hb h.1).prodMk
      (hd.continuousOn.comp continuousOn_snd fun p h => hb h.2.1)
  refine ⟨ContinuousOn.add ?_ ?_, fun p hpr => ?_⟩
  · refine hB.acont.comp hGc fun p h => ⟨hs h.1, hs h.2.1, fun he => ?_⟩
    have h1 : p.1 = p.2 := hinj (hb h.1) (hb h.2.1) he
    exact hG.up _ (shd_ball h.1) (h.2.2 h1)
  · refine Complex.continuousOn_arg.comp ((continuousOn_dd isOpen_ball hd).mono fun p h => ⟨hb h.1, hb h.2.1⟩) ?_
    exact fun p h => Complex.mem_slitPlane_iff.2 (.inl (hp _ (hb h.1) _ (hb h.2.1)))
  · have h1 : dd G p.1 p.2 ≠ 0 := fun h0 => by
      have := hp _ (hb hpr.1) _ (hb hpr.2.1)
      rw [h0] at this; simp at this
    have h2 : ArgOf (dd G p.1 p.2).arg (dd G p.1 p.2) := N27_1Fin.argOf_arg h1
    by_cases he : p.1 = p.2
    · have hi : 0 < p.1.im := hpr.2.2 he
      have h3 : G p.1 ∈ halfDisk r := flat_half hG hm ⟨hi, hb hpr.1⟩
      have h4 := argOf_product (hB.adiag _ h3) h2
      have h5 : dq (fun u => φ (G u)) p = deriv φ (G p.1) * dd G p.1 p.2 := by
        unfold dq dd
        rw [ite_eq_left he, ite_eq_left he, ← he]
        have h6 : HasDerivAt φ (deriv φ (G p.1)) (G p.1) :=
          (hB.diff.differentiableAt ((N27_1Fin.isOpen_H.inter isOpen_ball).mem_nhds h3)).hasDerivAt
        have h7 : HasDerivAt G (deriv G p.1) p.1 :=
          (hd.differentiableAt (isOpen_ball.mem_nhds (hb hpr.1))).hasDerivAt
        exact (h6.comp p.1 h7).deriv
      rw [h5, ← he] at *
      exact h4
    · have hne : G p.1 ≠ G p.2 := fun h => he (hinj (hb hpr.1) (hb hpr.2.1) h)
      have h4 := argOf_product (hB.aarg _ (hs hpr.1) _ (hs hpr.2.1) hne) h2
      have h5 : dq (fun u => φ (G u)) p = (φ (G p.2) - φ (G p.1)) / (G p.2 - G p.1) * dd G p.1 p.2 := by
        unfold dq dd
        rw [ite_eq_right he, ite_eq_right he, ← neg_sub (G p.2) (G p.1), ← neg_sub p.2 p.1, neg_div_neg_eq,
          div_mul_div_cancel₀ (sub_ne_zero.2 hne.symm)]
      rw [h5]; exact h4

end Side

/-- A flat map has divided differences with positive real part near the origin. -/
theorem flat_small {G : ℂ → ℂ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hG : FlatAt G 0 δ) :
    ∃ δ' ∈ Ioc 0 δ, (∀ u ∈ ball (0 : ℂ) δ', ∀ v ∈ ball (0 : ℂ) δ', 0 < (dd G u v).re) ∧
      MapsTo G (ball 0 δ') (ball (G 0) ε) := by
  have hd : DifferentiableOn ℂ G (ball 0 δ) := by
    have := hG.diff
    rwa [Complex.ofReal_zero] at this
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  have h1 : 0 < (dd G 0 0).re := by
    have := (hG.pos 0 (mem_ball_self hδ)).2
    rw [Complex.ofReal_zero] at this
    unfold dd; rwa [ite_eq_left rfl]
  have h2 : ContinuousAt (fun p : ℂ × ℂ => (dd G p.1 p.2).re) (0, 0) :=
    Complex.continuous_re.continuousAt.comp
      ((continuousOn_dd isOpen_ball hd).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨h0, h0⟩))
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 (h2.preimage_mem_nhds (Ioi_mem_nhds h1))
  have h3 : ContinuousAt G 0 := hd.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 (h3.preimage_mem_nhds (ball_mem_nhds _ hε))
  refine ⟨min δ (min ε₁ ε₂), ⟨lt_min hδ (lt_min hε₁ hε₂), min_le_left _ _⟩, fun u hu v hv => ?_, fun u hu =>
    hb₂ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)⟩
  have h4 : ball (0 : ℂ) (min δ (min ε₁ ε₂)) ⊆ ball 0 ε₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  refine hb₁ (show (u, v) ∈ ball ((0 : ℂ), (0 : ℂ)) ε₁ from ?_)
  rw [← ball_prod_same]
  exact ⟨h4 hu, h4 hv⟩

/-- **Two arguments of one map differ by a constant.** -/
theorem arg_const {d d' : Side} {e e' : PlaneRay} {F F' : ℂ ≃ₜ ℂ} {L L' : ℂ → ℂ → ℝ} {q s r q' s' r' δ : ℝ}
    {φ φ' G G' : ℂ → ℂ} {A A' : ℂ → ℂ → ℝ} {T T' : ℝ → ℝ} {z z' : ℂ} (hδ : 0 < δ)
    (hB : Bank d e F L q s r φ A T) (hB' : Bank d' e' F' L' q' s' r' φ' A' T') (hG : FlatAt G 0 δ)
    (hG' : FlatAt G' 0 δ) (hm : MapsTo G (ball 0 δ) (ball 0 r)) (hm' : MapsTo G' (ball 0 δ) (ball 0 r'))
    (hp : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, 0 < (dd G u v).re)
    (hp' : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, 0 < (dd G' u v).re)
    (he : ∀ u ∈ halfDisk δ, φ (G u) + z = φ' (G' u) + z') :
    ∃ K : ℝ, (∀ u ∈ halfDisk δ, A (G u) (G u) + (deriv G u).arg - (A' (G' u) (G' u) + (deriv G' u).arg) = K) ∧
      (∀ u ∈ shd δ, φ (G u) + z = φ' (G' u) + z') ∧
      ∀ u ∈ Ioo (-δ) δ, ∀ v ∈ Ioo (-δ) δ, u < v → A (G u) (G v) - A' (G' u) (G' v) = K := by
  obtain ⟨c, a⟩ := side_arg hB hG hm hp
  obtain ⟨c', a'⟩ := side_arg hB' hG' hm' hp'
  have hcl : ∀ {G : ℂ → ℂ}, FlatAt G 0 δ → ContinuousOn G (shd δ) := fun hG =>
    hG.diff.continuousOn.mono fun u hu => shd_ball hu
  have he' : EqOn (fun u => φ (G u) + z) (fun u => φ' (G' u) + z') (shd δ) := by
    refine EqOn.of_subset_closure (s := halfDisk δ) he ?_ ?_ half_shd shd_closure
    · exact (hB.cont.comp (hcl hG) (flat_shd hG hm)).add continuousOn_const
    · exact (hB'.cont.comp (hcl hG') (flat_shd hG' hm')).add continuousOn_const
  have hq : ∀ p ∈ Pr δ, dq (fun u => φ (G u)) p = dq (fun u => φ' (G' u)) p := by
    intro p hpr
    unfold dq
    by_cases h : p.1 = p.2
    · rw [ite_eq_left h, ite_eq_left h, ← deriv_add_const z, ← deriv_add_const (f := fun u => φ' (G' u)) z']
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(N27_1Fin.isOpen_H.inter isOpen_ball).mem_nhds
        (show p.1 ∈ halfDisk δ from ⟨hpr.2.2 h, mem_ball_zero_iff.2 hpr.1.2⟩)] with u hu using he u hu
    · rw [ite_eq_right h, ite_eq_right h]
      have h1 := he' hpr.1
      have h2 := he' hpr.2.1
      beta_reduce at h1 h2
      congr 1
      linear_combination h2 - h1
  have key := fun x hx y hy => connected_turn_constant (pr_connected δ) (c.sub c')
    (fun p hpr => argOf_diff (a p hpr) (hq p hpr ▸ a' p hpr)) (x := x) (y := y) hx hy
  set u₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I with hu₀
  have h0 : u₀ ∈ halfDisk δ := by
    refine ⟨?_, ?_⟩
    · show 0 < u₀.im
      simp [hu₀, hδ]
    · rw [mem_ball_zero_iff, hu₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hdiag : ∀ u ∈ halfDisk δ, (u, u) ∈ Pr δ := fun u hu => ⟨half_shd hu, half_shd hu, fun _ => hu.1⟩
  have hdd : ∀ (G : ℂ → ℂ) (u : ℂ), dd G u u = deriv G u := fun G u => ite_eq_left rfl
  have harg : ∀ {G : ℂ → ℂ}, FlatAt G 0 δ → (∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, 0 < (dd G u v).re) →
      ∀ u ∈ Ioo (-δ) δ, ∀ v ∈ Ioo (-δ) δ, u < v → (dd G u v).arg = 0 := by
    intro G hG hp u hu v hv huv
    refine Complex.arg_eq_zero_iff.2 ⟨(hp _ (mem_ball_zero_iff.2 (real_shd hu).2) _
      (mem_ball_zero_iff.2 (real_shd hv).2)).le, ?_⟩
    have h1 := hG.real u (shd_ball (real_shd hu)) (Complex.ofReal_im u)
    have h2 := hG.real v (shd_ball (real_shd hv)) (Complex.ofReal_im v)
    unfold dd
    rw [ite_eq_right (fun h => huv.ne (Complex.ofReal_injective h)), ← Complex.ofReal_sub, Complex.div_ofReal_im,
      Complex.sub_im, h1, h2]
    simp
  refine ⟨A (G u₀) (G u₀) + (deriv G u₀).arg - (A' (G' u₀) (G' u₀) + (deriv G' u₀).arg), fun u hu => ?_, he',
    fun u hu v hv huv => ?_⟩
  · have := key _ (hdiag u hu) _ (hdiag u₀ h0)
    simp only [Pi.sub_apply, hdd] at this
    exact this
  · have := key ((u : ℂ), (v : ℂ)) ⟨real_shd hu, real_shd hv, fun h => absurd (Complex.ofReal_injective h) huv.ne⟩ _
      (hdiag u₀ h0)
    simp only [Pi.sub_apply, hdd, harg hG hp u hu v hv huv, harg hG' hp' u hu v hv huv, add_zero] at this
    exact this

end IGBlueprint.Lib.N31_5Fin.Com
