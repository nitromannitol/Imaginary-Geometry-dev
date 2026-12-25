import IGBlueprint.Meetings
import IGBlueprint.Lib.PrintedHeightJumpTouch

/-! A chart which lies below a straight line: the line along which the chart is run back does not
touch the straight line just before the common point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

/-- The inverse of a continuous one-to-one function on a compact set is continuous. -/
lemma inv_cont {τ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hc : ContinuousOn τ K) (hi : InjOn τ K) :
    ContinuousOn (Function.invFunOn τ K) (τ '' K) := by
  rw [continuousOn_iff_isClosed]
  intro Z hZ
  refine ⟨τ '' (K ∩ Z), ((hK.inter_right hZ).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    have e : Function.invFunOn τ K (τ x) = x := hi.leftInvOn_invFunOn hx
    rw [mem_preimage, e] at h1
    exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hz⟩, rfl⟩, hy⟩
    have e : Function.invFunOn τ K (τ x) = x := hi.leftInvOn_invFunOn hx
    exact ⟨by rw [mem_preimage, e]; exact hz, hy⟩

/-- The time change of the chart can be run backwards near the common time. -/
lemma back {τ : ℝ → ℝ} {t : ℝ} (τc : ContinuousOn τ (Icc 0 1)) (τm : StrictAntiOn τ (Icc 0 1))
    (τ0 : τ 0 = t) :
    τ 1 < t ∧ ∃ θ : ℝ → ℝ, (∀ v ∈ Icc (τ 1) t, θ v ∈ Icc (0:ℝ) 1 ∧ τ (θ v) = v) ∧
      ContinuousOn θ (Icc (τ 1) t) ∧ θ t = 0 ∧ StrictAntiOn θ (Icc (τ 1) t) ∧
      ∀ η > 0, ∃ δ > 0, ∀ v ∈ Icc (t-δ) t, v ∈ Icc (τ 1) t ∧ θ v < η := by
  have z1 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have lt : τ 1 < t := τ0 ▸ τm z1 o1 zero_lt_one
  set θ := Function.invFunOn τ (Icc (0:ℝ) 1) with hθ
  have img : τ '' Icc (0:ℝ) 1 = Icc (τ 1) t := by
    refine Subset.antisymm ?_ ?_
    · rintro v ⟨x, hx, rfl⟩
      exact ⟨τm.antitoneOn hx o1 hx.2, τ0 ▸ τm.antitoneOn z1 hx hx.1⟩
    · rw [← τ0]
      exact intermediate_value_Icc' zero_le_one τc
  have val : ∀ v ∈ Icc (τ 1) t, θ v ∈ Icc (0:ℝ) 1 ∧ τ (θ v) = v := by
    intro v hv
    rw [← img] at hv
    exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have cont : ContinuousOn θ (Icc (τ 1) t) := img ▸ inv_cont isCompact_Icc τc τm.injOn
  have tt : t ∈ Icc (τ 1) t := ⟨lt.le, le_rfl⟩
  have t0 : θ t = 0 := τm.injOn (val t tt).1 z1 (by rw [(val t tt).2, τ0])
  have anti : StrictAntiOn θ (Icc (τ 1) t) := by
    intro v hv w hw vw
    refine lt_of_not_ge fun h => ?_
    have := τm.antitoneOn (val v hv).1 (val w hw).1 h
    rw [(val v hv).2, (val w hw).2] at this
    exact absurd vw (not_lt.2 this)
  refine ⟨lt, θ, val, cont, t0, anti, fun η η0 => ?_⟩
  obtain ⟨δ, δ0, hd⟩ := Metric.continuousWithinAt_iff.1 (cont t tt) η η0
  refine ⟨min (δ/2) (t - τ 1), lt_min (half_pos δ0) (by linarith), fun v hv => ?_⟩
  have m1 := min_le_left (δ/2) (t - τ 1)
  have m2 := min_le_right (δ/2) (t - τ 1)
  have vm : v ∈ Icc (τ 1) t := ⟨by linarith [hv.1], hv.2⟩
  refine ⟨vm, ?_⟩
  have := hd vm (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
  rw [t0, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

/-- Near the common point the chart lies below the straight line. -/
lemma below (F : Flattening) {A : ℝ → ℂ} {Ia : Set ℝ} {s d : ℝ} {ψ : ℂ → ℂ} (d0 : 0 < d)
    (sub : Icc (s-d) (s+d) ⊆ Ia) (Ac : ContinuousOn A (Icc (s-d) (s+d)))
    (Aim : ∀ u ∈ Icc (s-d) (s+d), (F.F (A u)).im = 0)
    (Are : StrictMonoOn (fun u => (F.F (A u)).re) (Icc (s-d) (s+d)))
    (A0 : F.F (A s) = 0)
    (ψc : ContinuousOn ψ ({z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1)) (ψ0 : ψ 0 = A s)
    (avoid : ∀ z : ℂ, 0 < z.im → ψ z ∉ A '' Ia)
    (neg : ∀ η : ℝ, 0 < η → ∃ x : ℝ, x ∈ Ioo 0 η ∧ x ≤ 1 ∧ (F.F (ψ (x:ℂ))).im < 0) :
    ∃ η > 0, ∀ z : ℂ, 0 < z.im → ‖z‖ < η → (F.F (ψ z)).im < 0 := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  set S : Set ℂ := U ∪ ((↑) : ℝ → ℂ) '' Icc 0 1 with hS
  set q : ℝ → ℝ := fun u => (F.F (A u)).re with hq
  have sm : s ∈ Icc (s-d) (s+d) := ⟨by linarith, by linarith⟩
  have lm : s - d ∈ Icc (s-d) (s+d) := ⟨le_rfl, by linarith⟩
  have rm : s + d ∈ Icc (s-d) (s+d) := ⟨by linarith, le_rfl⟩
  have q0 : q s = 0 := by simp [hq, A0]
  have ql : q (s-d) < 0 := q0 ▸ Are lm sm (by linarith)
  have qr : 0 < q (s+d) := q0 ▸ Are sm rm (by linarith)
  set α := min (-q (s-d)) (q (s+d)) with hα
  have α0 : 0 < α := lt_min (by linarith) qr
  have qc : ContinuousOn q (Icc (s-d) (s+d)) :=
    continuous_re.comp_continuousOn (F.F.continuous.comp_continuousOn Ac)
  have cover : ∀ w : ℂ, (F.F w).im = 0 → ‖F.F w‖ < α → w ∈ A '' Ia := by
    intro w w0 wn
    have h1 := (abs_re_le_norm (F.F w)).trans_lt wn
    rw [abs_lt] at h1
    have m1 := min_le_left (-q (s-d)) (q (s+d))
    have m2 := min_le_right (-q (s-d)) (q (s+d))
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc (show s - d ≤ s + d by linarith) qc
      (show (F.F w).re ∈ Icc (q (s-d)) (q (s+d)) from ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    refine ⟨u, sub hu, F.F.injective (Complex.ext e ?_)⟩
    rw [w0]; exact Aim u hu
  have zS : (0:ℂ) ∈ S := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, ofReal_zero⟩
  have c0 : ContinuousWithinAt (fun z => F.F (ψ z)) S 0 :=
    F.F.continuous.continuousAt.comp_continuousWithinAt (ψc 0 zS)
  obtain ⟨η, η0, hη⟩ := Metric.continuousWithinAt_iff.1 c0 α α0
  set D : Set ℂ := U ∩ ball (0:ℂ) η with hD
  have Dp : IsPreconnected D :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) η)).isPreconnected
  have DS : D ⊆ S := fun z hz => Or.inl hz.1
  set g : ℂ → ℝ := fun z => (F.F (ψ z)).im with hg
  have gc : ContinuousOn g D :=
    continuous_im.comp_continuousOn (F.F.continuous.comp_continuousOn (ψc.mono DS))
  have gne : ∀ z ∈ D, g z ≠ 0 := by
    intro z hz e
    have := hη (DS hz) (mem_ball.1 hz.2)
    rw [ψ0, A0, dist_zero_right] at this
    exact avoid z hz.1 (cover _ e this)
  obtain ⟨x, hx, x1, xn⟩ := neg η η0
  have xS : (x:ℂ) ∈ S := Or.inr ⟨x, ⟨hx.1.le, x1⟩, rfl⟩
  have cx : Tendsto g (𝓝[U] (x:ℂ)) (𝓝 (g x)) :=
    (continuous_im.continuousAt.comp_continuousWithinAt
      (F.F.continuous.continuousAt.comp_continuousWithinAt (ψc x xS))).mono subset_union_left
  have : (𝓝[U] (x:ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hU, Complex.closure_setOf_lt_im]
    simp
  have xD : (x:ℂ) ∈ ball (0:ℂ) η := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  obtain ⟨z1, z1n, z1D⟩ : ∃ z, g z < 0 ∧ z ∈ D := by
    have h2 : ∀ᶠ z in 𝓝[U] (x:ℂ), z ∈ D := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds xD)]
        with z h3 h4 using ⟨h3, h4⟩
    exact ((cx.eventually_lt_const xn).and h2).exists
  refine ⟨η, η0, fun z z0 zn => ?_⟩
  have zD : z ∈ D := ⟨z0, mem_ball_zero_iff.2 zn⟩
  refine lt_of_not_ge fun h => ?_
  obtain ⟨c, cD, e⟩ := Dp.intermediate_value z1D zD gc ⟨z1n.le, h⟩
  exact gne c cD e

/-- The line along which the chart is run back does not touch the straight line just before the common
point. -/
lemma apart (F : Flattening) (hF : PairLift univ F.F F.L) {A B : ℝ → ℂ} {s t d : ℝ} {ψ : ℂ → ℂ}
    {τ : ℝ → ℝ} (d0 : 0 < d) (Aim : ∀ u ∈ Icc (s-d) (s+d), (F.F (A u)).im = 0)
    (Are : StrictMonoOn (fun u => (F.F (A u)).re) (Icc (s-d) (s+d))) (A0 : F.F (A s) = 0)
    (ψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    (ψc : ContinuousOn ψ ({z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    (ψi : InjOn ψ ({z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    (τc : ContinuousOn τ (Icc 0 1)) (τm : StrictAntiOn τ (Icc 0 1)) (τ0 : τ 0 = t)
    (ψτ : ∀ x ∈ Icc (0:ℝ) 1, ψ (x:ℂ) = B (τ x)) (meet : A s = B t)
    (low : ∃ η > 0, ∀ z : ℂ, 0 < z.im → ‖z‖ < η → (F.F (ψ z)).im < 0) :
    ∃ δ > 0, ∀ v ∈ Ico (t-δ) t, ∀ u ∈ Ioc s (s+δ), A u ≠ B v := by
  obtain ⟨η, η0, low⟩ := low
  obtain ⟨lt, θ, val, -, t0, anti, small⟩ := back τc τm τ0
  by_contra no
  push Not at no
  have tt : t ∈ Icc (τ 1) t := ⟨lt.le, le_rfl⟩
  have pos : ∀ v ∈ Icc (τ 1) t, v < t → 0 < θ v := fun v hv h => t0 ▸ anti hv tt h
  have sm : s ∈ Icc (s-d) (s+d) := ⟨by linarith, by linarith⟩
  obtain ⟨δ0, δ00, hs⟩ := small (η/2) (half_pos η0)
  set δ1 := min δ0 d with hδ1
  have δ10 : 0 < δ1 := lt_min δ00 d0
  obtain ⟨v, hv, u, hu, e⟩ := no δ1 δ10
  have v0 := hs v ⟨by linarith [hv.1, min_le_left δ0 d], hv.2.le⟩
  set δ2 := min δ1 (min (u - s) (t - v) / 2) with hδ2
  have mpos : 0 < min (u - s) (t - v) := lt_min (by linarith [hu.1]) (by linarith [hv.2])
  have δ20 : 0 < δ2 := lt_min δ10 (half_pos mpos)
  have δ2a : δ2 ≤ δ1 := min_le_left _ _
  have δ2b : δ2 < u - s := by
    have h1 := min_le_right δ1 (min (u - s) (t - v) / 2)
    have h2 := min_le_left (u - s) (t - v)
    linarith
  have δ2c : δ2 < t - v := by
    have h1 := min_le_right δ1 (min (u - s) (t - v) / 2)
    have h2 := min_le_right (u - s) (t - v)
    linarith
  obtain ⟨v', hv', u', hu', e'⟩ := no δ2 δ20
  have v0' := hs v' ⟨by linarith [hv'.1, min_le_left δ0 d], hv'.2.le⟩
  set y := θ v with hy
  set y' := θ v' with hy'
  have y'0 : 0 < y' := pos v' v0'.1 hv'.2
  have yy : y' < y := anti v0.1 v0'.1 (by linarith [hv'.1])
  have um : u ∈ Icc (s-d) (s+d) :=
    ⟨by linarith [hu.1], by linarith [hu.2, min_le_right δ0 d]⟩
  have um' : u' ∈ Icc (s-d) (s+d) :=
    ⟨by linarith [hu'.1], by linarith [hu'.2, min_le_right δ0 d]⟩
  have Fy : F.F (ψ (y:ℂ)) = F.F (A u) := by
    rw [ψτ y (val v v0.1).1, (val v v0.1).2, e]
  have Fy' : F.F (ψ (y':ℂ)) = F.F (A u') := by
    rw [ψτ y' (val v' v0'.1).1, (val v' v0'.1).2, e']
  have F0 : F.F (ψ ((0:ℝ):ℂ)) = 0 := by
    rw [ψτ 0 ⟨le_rfl, zero_le_one⟩, τ0, ← meet, A0]
  have y1 : y ≤ 1 := (val v v0.1).1.2
  have sub : Icc (0:ℝ) y ⊆ Icc 0 1 := Icc_subset_Icc_right y1
  have msub : ({z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 y)
      ⊆ {z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1 :=
    union_subset_union_right _ (image_mono sub)
  have hL : ContinuousOn (fun p : ℂ × ℂ => F.L p.1 p.2) {p | p.1 ≠ p.2} :=
    hF.1.mono fun p hp => ⟨mem_univ _, mem_univ _, hp⟩
  refine touch_order F.F F.L hL (fun z w h => (hF.2 z trivial w trivial h).1.2) ψ (x₀ := 0)
    (x₁ := y') (x₂ := y) (R := y) y'0 yy (by linarith [y'0]) ψd (ψc.mono msub) (ψi.mono msub)
    (fun z z0 zn => low z z0 ?_) (by rw [F0, zero_im]) (by rw [Fy']; exact Aim u' um')
    (by rw [Fy]; exact Aim u um) ?_ ?_
  · have h1 := norm_le_norm_sub_add z (((0 + y)/2 : ℝ) : ℂ)
    have h2 : ‖(((0 + y)/2 : ℝ) : ℂ)‖ = y/2 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [y'0]), zero_add]
    have h3 : y < η/2 := v0.2
    linarith
  · rw [F0, Fy', zero_re]
    have := Are sm um' hu'.1
    simpa [A0] using this
  · rw [Fy', Fy]
    exact Are um' um (by linarith [hu'.2])

/-- One radius on which the two arcs, the straightness and the side all hold. -/
lemma radius (F : Flattening) {A B : ℝ → ℂ} {Ia Ib : Set ℝ} {s t : ℝ}
    (Aarc : ∃ d > 0, Icc (s-d) (s+d) ⊆ Ia ∧ ContinuousOn A (Icc (s-d) (s+d)) ∧
      InjOn A (Icc (s-d) (s+d)))
    (Barc : ∃ d > 0, Icc (t-d) (t+d) ⊆ Ib ∧ ContinuousOn B (Icc (t-d) (t+d)) ∧
      InjOn B (Icc (t-d) (t+d)))
    (Aflat : ∃ N ∈ 𝓝 s, StrictMonoOn (fun u => (F.F (A u)).re) N ∧ ∀ u ∈ N, (F.F (A u)).im = 0)
    (Ble : ∀ᶠ v in 𝓝[<] t, (F.F (B v)).im ≤ 0) :
    ∃ d > 0, Icc (s-d) (s+d) ⊆ Ia ∧ ContinuousOn A (Icc (s-d) (s+d)) ∧
      InjOn A (Icc (s-d) (s+d)) ∧ (∀ u ∈ Icc (s-d) (s+d), (F.F (A u)).im = 0) ∧
      StrictMonoOn (fun u => (F.F (A u)).re) (Icc (s-d) (s+d)) ∧ Icc (t-d) (t+d) ⊆ Ib ∧
      ContinuousOn B (Icc (t-d) (t+d)) ∧ InjOn B (Icc (t-d) (t+d)) ∧
      ∀ v ∈ Ico (t-d) t, (F.F (B v)).im ≤ 0 := by
  obtain ⟨d1, d10, sub1, Ac1, Ai1⟩ := Aarc
  obtain ⟨d2, d20, sub2, Bc2, Bi2⟩ := Barc
  obtain ⟨N, hN, Nmono, Nim⟩ := Aflat
  obtain ⟨e3, e30, he3⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨e4, e40, he4⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 Ble)
  set d := min (min d1 d2) (min e3 e4 / 2) with hd'
  have d0 : 0 < d := lt_min (lt_min d10 d20) (half_pos (lt_min e30 e40))
  have dd1 : d ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have dd2 : d ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have dd3 : d < e3 := by
    have h1 : d ≤ min e3 e4 / 2 := min_le_right _ _
    linarith [min_le_left e3 e4]
  have dd4 : d < e4 := by
    have h1 : d ≤ min e3 e4 / 2 := min_le_right _ _
    linarith [min_le_right e3 e4]
  have Asub : Icc (s-d) (s+d) ⊆ Icc (s-d1) (s+d1) := Icc_subset_Icc (by linarith) (by linarith)
  have AN : Icc (s-d) (s+d) ⊆ N := by
    intro u hu
    refine he3 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have Ac := Ac1.mono Asub
  have Aim : ∀ u ∈ Icc (s-d) (s+d), (F.F (A u)).im = 0 := fun u hu => Nim u (AN hu)
  have Are := Nmono.mono AN
  have Ble' : ∀ v ∈ Ico (t-d) t, (F.F (B v)).im ≤ 0 := by
    intro v hv
    refine he4 ?_ hv.2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]
  have Bsub : Icc (t-d) (t+d) ⊆ Icc (t-d2) (t+d2) := Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨d, d0, Asub.trans sub1, Ac, Ai1.mono Asub, Aim, Are, Bsub.trans sub2, Bc2.mono Bsub,
    Bi2.mono Bsub, Ble'⟩

/-- The upper half plane with a segment of the real line. -/
def dom (a b : ℝ) : Set ℂ := {z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc a b

end IGBlueprint.PrintedHeightJump.Wind
