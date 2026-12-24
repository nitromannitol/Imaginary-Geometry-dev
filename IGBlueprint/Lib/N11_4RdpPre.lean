import IGBlueprint.Lib.N11_4RdpRte

/-!
# Node 11.4, `RearStep`: the path from the tip of a crossing

As `N11_4RotTip`, for a chord `d` of which only this is known: `Cutd`, its region is a component of the complement of a cut `C`,
and `C` consists of the crossing and of bad points. `preK_near`: near one crossing the margins do not depend on the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4Rot
open IGBlueprint.Lib.N11_4Fre (FreeDomain)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

variable {J : Junction} {r₀ : ℝ} {K₁ U S₀ : Set Sph}

/-- What is used of a chord which starts at the tip of the crossing `k`. -/
structure Cutd (J : Junction) (K₁ : Set Sph) (d : ChordData) (k : Curve) (C : Set Sph) : Prop where
  good : d.good
  crossing : k ∈ (J.box .redraw).F.K
  start : k.run 0 = d.f (pt 0)
  off : d.region ⊆ Cᶜ
  soak : ∀ A : Set Sph, IsPreconnected A → A ⊆ Cᶜ → (A ∩ d.region).Nonempty → A ⊆ d.region
  edge : ∀ p ∈ closure d.region, p ∉ d.region → p ∈ C
  sub : k.trace ⊆ C
  cases : ∀ p ∈ C, p ∈ k.trace ∨ BadK J K₁ p
  tip_inj : ∀ v ∈ closure half, d.f v = d.f (pt 0) → v = pt 0
  goal : BadK J K₁ (d.f pole)
  read : ∀ (s : Side) (y : ℝ), 0 ≤ y → d.w.cum s y ≠ 0 → BadK J K₁ (d.f (realPt (s.sign * y)))

/-- **A short arc from the tip.** -/
theorem arcK {d : ChordData} (hd : d.good) {κ₁ : ℝ} (hκ : 0 < κ₁) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧ α 0 = mob I (d.f (pt 0)) ∧
      (∀ u ∈ Ioc (0:ℝ) 1, α u ∈ mob I '' d.region) ∧ ∀ u ∈ Icc (0:ℝ) 1, α u ∈ ball (α 0) κ₁ := by
  set F : ℝ → ℂ := fun u => mob I (d.f (pt ((u : ℂ) * I))) with hF
  have m : ∀ u : ℝ, 0 ≤ u → pt ((u : ℂ) * I) ∈ closure half := fun u hu => mem_closure_pt.2 (by simpa using hu)
  have mi : ∀ u : ℝ, 0 < u → pt ((u : ℂ) * I) ∈ half := fun u hu => mem_half.2 (by simpa using hu)
  have hFc : ContinuousOn F (Ici 0) := by
    refine (dsc_cont.comp hd.2.1.2 fun p hp => f_closure hd hp).comp ?_ fun u hu => m u hu
    exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * I)).continuousOn
  have hF0 : F 0 = mob I (d.f (pt 0)) := by
    show mob I (d.f (pt (((0:ℝ) : ℂ) * I))) = _
    rw [Complex.ofReal_zero, zero_mul]
  have hFd : ∀ u : ℝ, 0 < u → F u ∈ mob I '' d.region := fun u hu => ⟨_, ⟨_, mi u hu, rfl⟩, rfl⟩
  have hzero : pt 0 ∉ half := fun h => by have := mem_half.1 h; simp at this
  have hFn : F 0 ∉ mob I '' d.region := by
    rintro ⟨p, hp, e⟩
    rw [hF0] at e
    have h2 := dsc_inj (subset_closure (hd.2.2 hp)) (f_closure hd zero_mem_closure_half) e
    exact bd_off hd zero_mem_closure_half hzero (h2 ▸ hp)
  have hFi : InjOn F (Ici 0) := by
    intro a ha b hb e
    rcases (show (0:ℝ) ≤ a from ha).eq_or_lt with ha0 | ha0 <;> rcases (show (0:ℝ) ≤ b from hb).eq_or_lt with hb0 | hb0
    · rw [← ha0, ← hb0]
    · exact (hFn (by rw [ha0, e]; exact hFd b hb0)).elim
    · exact (hFn (by rw [hb0, ← e]; exact hFd a ha0)).elim
    · have e1 := dsc_inj (f_closure hd (m a ha)) (f_closure hd (m b hb)) e
      have e2 := hd.2.1.1.2.2.1.injOn (mi a ha0) (mi b hb0) e1
      have e3 := mul_right_cancel₀ Complex.I_ne_zero (pt_inj e2)
      exact Complex.ofReal_injective e3
  obtain ⟨τ, hτ, hτb⟩ := Metric.continuousWithinAt_iff.1 (hFc 0 (mem_Ici.2 le_rfl)) κ₁ hκ
  have hτ2 : 0 < τ / 2 := by positivity
  have mt : ∀ u ∈ Icc (0:ℝ) 1, u * (τ / 2) ∈ Ici (0:ℝ) := fun u hu => mul_nonneg hu.1 hτ2.le
  refine ⟨fun u => F (u * (τ / 2)), hFc.comp (by fun_prop) mt,
    fun a ha b hb e => mul_right_cancel₀ hτ2.ne' (hFi (mt a ha) (mt b hb) e), ?_,
    fun u hu => hFd _ (mul_pos hu.1 hτ2), fun u hu => ?_⟩
  · simpa using hF0
  · have := hτb (mt u hu) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mt u hu)]
      nlinarith [hu.2])
    simpa using this

/-- A path from the tip with margins. -/
structure PreK (J : Junction) (K₁ : Set Sph) (d : ChordData) (c₀ ε m : ℝ) (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) : Prop where
  path : ContinuousOn lam (Icc 0 1)
  inj : InjOn lam (Icc 0 1)
  start : lam 0 = mob I (d.f (pt 0))
  inside : ∀ u ∈ Ioc (0:ℝ) 1, lam u ∈ mob I '' d.region
  time : u₀ ∈ Ioo (0:ℝ) 1
  base : ball (lam u₀) c₀ ⊆ mob I '' d.region
  first : al 0 = 0
  last : al ((J.box .redraw).X.broad.n - 1) = u₀
  mono : ∀ i < (J.box .redraw).X.broad.n - 1, al i ≤ al (i + 1)
  patches : ∀ i < (J.box .redraw).X.broad.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - lam u‖ ≤ ε →
    z ∈ (J.box .redraw).X.broad.patch i
  bad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, BadK J K₁ p → m < ‖mob I p - lam u‖

theorem PreK.anti {d : ChordData} {c₀ ε m c₀' ε' m' : ℝ} {lam : ℝ → ℂ} {u₀ : ℝ} {al : ℕ → ℝ} (h : PreK J K₁ d c₀ ε m lam u₀ al) (h1 : c₀' ≤ c₀)
    (h2 : ε' ≤ ε) (h3 : m' ≤ m) : PreK J K₁ d c₀' ε' m' lam u₀ al :=
  { h with
    base := (ball_subset_ball h1).trans h.base
    patches := fun i hi u hu z hz hzu => h.patches i hi u hu z hz (hzu.trans h2)
    bad := fun u hu p hp hb => h3.trans_lt (h.bad u hu p hp hb) }

/-- **The path of a chord near a given crossing.** -/
theorem preK_near (hs : R11w.Rom.Site J .redraw) (D : FreeDomain J r₀ K₁ U S₀) {x₀ : Curve} (hx : x₀ ∈ (J.box .redraw).F.K) :
    ∃ η c₀ ε m : ℝ, 0 < η ∧ 0 < c₀ ∧ 0 < ε ∧ 0 < m ∧ ∀ (d : ChordData) (k : Curve) (C : Set Sph), Cutd J K₁ d k C →
      x₀.fd k < η → ∃ (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ), PreK J K₁ d c₀ ε m lam u₀ al := by
  obtain ⟨hlab, -, -, -⟩ := site_box hs
  have hv := hlab.valid
  obtain ⟨β, u₀, al, e, m, he, hm, R⟩ := rtK_exists hs D hx
  have hn2 := (site_tube hs).1
  set N := (J.box .redraw).X.broad.n with hN
  have hxh := (cross_half hv hx).trans subset_closure
  have hxc : IsCompact x₀.trace := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont x₀)
  have hβn : ∀ u ∈ Icc (0:ℝ) 1, ‖β u‖ < 1 := fun u hu => by
    obtain ⟨p, hp, e⟩ := R.inside u hu
    exact e ▸ dsc_lt hp
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := first_time N (al := al) R.nonneg
  have hτu : τ ≤ u₀ := by
    by_contra h
    have h1 := hτ2 (N - 1) (by omega) (R.last ▸ not_le.1 h)
    rw [R.last] at h1
    exact R.time.1.ne' h1
  obtain ⟨κ', hκ', G6⟩ := leave R.path R.inj hτ
  set k0 := min (κ' / 2) (min (m / 4) (e / 4)) with hk0
  have hk00 : 0 < k0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have b1 : k0 ≤ κ' / 2 := min_le_left _ _
  have b2 : k0 ≤ m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : k0 ≤ e / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₁, hκ₁, hκ₁κ, G7⟩ := tip_scale hv hk00
  obtain ⟨s₁, hs0, hs1, hsτ, hsβ⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ s₁ ≤ τ ∧ ‖β s₁ - β 0‖ < κ₁ / 2 := by
    obtain ⟨σ, hσ, h⟩ := Metric.continuousWithinAt_iff.1 (R.path 0 I0) (κ₁ / 2) (by positivity)
    have h1 : 0 < min (σ / 2) τ := lt_min (by positivity) hτ
    have h2 : min (σ / 2) τ ≤ 1 := (min_le_right _ _).trans (by linarith)
    refine ⟨min (σ / 2) τ, h1, h2, min_le_right _ _, ?_⟩
    have := h (x := min (σ / 2) τ) ⟨h1.le, h2⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h1]
      linarith [min_le_left (σ / 2) τ])
    rwa [dist_eq_norm] at this
  -- the later route is away from the crossing
  obtain ⟨g, hg, G8⟩ : ∃ g : ℝ, 0 < g ∧ ∀ u ∈ Icc s₁ 1, ∀ p ∈ x₀.trace, g ≤ ‖mob I p - β u‖ := by
    have h1 : IsCompact (β '' Icc s₁ 1) := isCompact_Icc.image_of_continuousOn (R.path.mono (Icc_subset_Icc_left hs0.le))
    have h2 : IsCompact (mob I '' x₀.trace) := hxc.image_of_continuousOn (dsc_cont.mono hxh)
    have h3 : Disjoint (mob I '' x₀.trace) (β '' Icc s₁ 1) := disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨u, hu, e⟩
      exact R.off u ⟨hs0.trans_le hu.1, hu.2⟩ p hp e.symm)
    obtain ⟨g, hg, h4⟩ := h3.exists_thickenings h2 h1.isClosed
    refine ⟨g, hg, fun u hu p hp => ?_⟩
    by_contra hcon
    refine disjoint_left.1 h4 (self_subset_thickening hg _ (mem_image_of_mem _ hp)) ?_
    exact mem_thickening_iff.2 ⟨β u, mem_image_of_mem _ hu, by rw [dist_eq_norm]; exact not_le.1 hcon⟩
  set η := min (κ₁ / 18) (g / 18) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have d1 : η ≤ κ₁ / 18 := min_le_left _ _
  have d2 : η ≤ g / 18 := min_le_right _ _
  set c₀ := min (g / 2) m with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by positivity) hm
  set ε := min (e / 2) (m / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have ε1 : ε ≤ e / 2 := min_le_left _ _
  refine ⟨η, c₀, ε, m / 2, hη0, hc₀0, hε0, by positivity, fun d k C ok hxk => ?_⟩
  have hkK : k ∈ (J.box .redraw).F.K := ok.crossing
  have hkh := (cross_half hv hkK).trans subset_closure
  obtain ⟨n1, n2⟩ := curve_near hxk
  have hγ0 : dpath k 0 = mob I (d.f (pt 0)) := congrArg (mob I) ok.start
  have hγI := dpath_image k
  have hnear : ‖dpath k 0 - β 0‖ < κ₁ / 2 := by
    have h1 : ‖mob I (k.run 0) - mob I (x₀.run 0)‖ ≤ 9 * sdist (k.run 0) (x₀.run 0) := dsc_lip (hkh ⟨0, I0, rfl⟩) (hxh ⟨0, I0, rfl⟩)
    have h2 : sdist (k.run 0) (x₀.run 0) < η := by rw [CurveBorel.sdist_comm]; exact n1
    rw [R.start]
    exact h1.trans_lt (by linarith)
  -- the route is away from the crossing of the chord
  have hoff : ∀ u ∈ Icc s₁ 1, ∀ p ∈ k.trace, g / 2 ≤ ‖mob I p - β u‖ := fun u hu p hp => by
    obtain ⟨q, hq, h1⟩ := n2 p hp
    have h2 : ‖mob I q - mob I p‖ ≤ 9 * sdist q p := dsc_lip (hxh hq) (hkh hp)
    have h3 := G8 u hu q hq
    have h4 := norm_sub_le_norm_sub_add_norm_sub (mob I q) (mob I p) (β u)
    linarith
  obtain ⟨s, hsI, h1, h2⟩ := G7 k hkK
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := arcK ok.good hκ₁
  have a3' : α 0 = dpath k 0 := a3.trans hγ0.symm
  rw [a3'] at a5
  have hrh : d.region ⊆ half := ok.good.2.2
  have hDk : ∀ y ∈ mob I '' d.region, y ∉ dpath k '' Icc 0 1 := by
    rintro _ ⟨p, hp, rfl⟩ h
    rw [hγI] at h
    obtain ⟨q, hq, e⟩ := h
    have h3 := dsc_inj (hkh hq) (subset_closure (hrh hp)) e
    exact ok.off hp (ok.sub (h3 ▸ hq))
  have hbig : ball (dpath k 0) k0 ⊆ ball (β 0) (2 * k0) := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have := norm_sub_le_norm_sub_add_norm_sub y (dpath k 0) (β 0)
    linarith
  have hβ1 : β 1 ∉ ball (dpath k 0) k0 := fun h => by
    have h3 := hbig h
    rw [mem_ball, dist_eq_norm] at h3
    linarith [G6 1 I1 (by linarith)]
  obtain ⟨lam, s₂, Q, hs2, c1, c2, c3, c4, c5, q1, q2, q3, q4, q5⟩ := tip_route (dpath_cont hkh)
    (dpath_inj hkh (hv.2.2.2.2.2.2.2.1 k hkK).1) hsI hκ₁κ h1 h2 a1 a2 a3' (fun u hu h => hDk _ (a4 u hu) h) a5 hs0 hs1
    (R.path.mono (Icc_subset_Icc_left hs0.le)) (R.inj.mono (Icc_subset_Icc_left hs0.le))
    (by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (β s₁) (β 0) (dpath k 0)
      rw [norm_sub_rev (β 0)] at this
      linarith)
    (fun u hu h => by
      rw [hγI] at h
      obtain ⟨p, hp, e⟩ := h
      have h3 := hoff u hu p hp
      rw [e, sub_self, norm_zero] at h3
      linarith) hβ1
  have hs20 : 0 < s₂ := hs0.trans_le hs2.1
  -- `lam` early is near the start of the route
  have early : ∀ u ∈ Icc 0 s₂, ‖lam u - β 0‖ < 2 * k0 := fun u hu => by
    have := hbig (c5 u hu)
    rwa [mem_ball, dist_eq_norm] at this
  have hs2τ : s₂ < τ := G6 s₂ ⟨hs20.le, hs2.2.le⟩ (by
    have := early s₂ ⟨hs20.le, le_rfl⟩
    rw [c4 s₂ ⟨le_rfl, hs2.2.le⟩] at this
    linarith)
  have hbad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, BadK J K₁ p → m / 2 < ‖mob I p - lam u‖ := by
    intro u hu p hp hb
    rcases le_total u s₂ with h | h
    · have h3 := R.bad 0 I0 p hp hb
      have h4 := early u ⟨hu.1, h⟩
      have := norm_sub_le_norm_sub_add_norm_sub (mob I p) (lam u) (β 0)
      linarith
    · rw [c4 u ⟨h, hu.2⟩]
      linarith [R.bad u hu p hp hb]
  -- a point near the route, off the crossing, is off the cut
  have free : ∀ v ∈ Icc (0:ℝ) 1, ∀ y : ℂ, ‖y - β v‖ < m → y ∉ dpath k '' Icc 0 1 → Ez I y ∈ (C)ᶜ := by
    intro v hv y hy hyk h
    have h3 : ‖y‖ < 1 := disc_room (hβn v hv) (fun p hp hn => R.bad v hv p hp (Or.inl (Or.inl hn))) hy
    have h4 : Ez I y ∈ closure half := Ez_mem I_im_pos.le h3.le
    rcases ok.cases _ h with h5 | h5
    · exact hyk (hγI ▸ ⟨_, h5, mob_Ez I_im_pos y⟩)
    · have h6 := R.bad v hv _ h4 h5
      rw [mob_Ez I_im_pos] at h6
      exact absurd hy (not_lt.2 h6.le)
  -- what is connected near the route is in the region
  have soak : ∀ A : Set ℂ, IsPreconnected A → (∀ y ∈ A, (∃ v ∈ Icc (0:ℝ) 1, ‖y - β v‖ < m) ∧ y ∉ dpath k '' Icc 0 1) →
      (A ∩ mob I '' d.region).Nonempty → A ⊆ mob I '' d.region := by
    rintro A hA h ⟨y, hy, p, hp, e⟩
    have h3 : Ez I '' A ⊆ d.region := by
      refine ok.soak _ (hA.image _ (Ez_cont I_im_pos).continuousOn) ?_ ⟨p, ⟨y, hy, ?_⟩, hp⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨⟨v, hv, h4⟩, h5⟩ := h y hy
        exact free v hv y h4 h5
      · rw [← e, Ez_mob I_im_pos (subset_closure (hrh hp))]
    exact fun y hy => ⟨_, h3 ⟨y, hy, rfl⟩, mob_Ez I_im_pos y⟩
  have hβk : ∀ u ∈ Icc s₁ 1, β u ∉ dpath k '' Icc 0 1 := fun u hu h => by
    rw [hγI] at h
    obtain ⟨p, hp, e⟩ := h
    have h3 := hoff u hu p hp
    rw [e, sub_self, norm_zero] at h3
    linarith
  have hin : ∀ u ∈ Ioc (0:ℝ) 1, lam u ∈ mob I '' d.region := by
    have h3 : IsPreconnected (Q ∪ β '' Icc s₁ 1) := by
      refine q1.union (β s₂) ?_ (mem_image_of_mem _ ⟨hs2.1, hs2.2.le⟩)
        (isPreconnected_Icc.image _ (R.path.mono (Icc_subset_Icc_left hs0.le)))
      rw [← c4 s₂ ⟨le_rfl, hs2.2.le⟩]
      exact q3 s₂ ⟨hs20, hs2.2⟩
    have h4 := soak _ h3 (fun y hy => by
      have hself : ∀ v, ‖β v - β v‖ < m := fun v => by rw [sub_self, norm_zero]; exact hm
      rcases hy with hy | ⟨u, hu, rfl⟩
      · refine ⟨?_, disjoint_left.1 q4 hy⟩
        rcases q5 hy with h | ⟨u, hu, rfl⟩
        · have h5 := hbig h
          rw [mem_ball, dist_eq_norm] at h5
          exact ⟨0, I0, by linarith⟩
        · exact ⟨u, ⟨hs0.le.trans hu.1, hu.2.le⟩, hself u⟩
      · exact ⟨⟨u, ⟨hs0.le.trans hu.1, hu.2⟩, hself u⟩, hβk u hu⟩) ⟨α 1, Or.inl q2, a4 1 ⟨one_pos, le_rfl⟩⟩
    intro u hu
    rcases hu.2.lt_or_eq with h | rfl
    · exact h4 (Or.inl (q3 u ⟨hu.1, h⟩))
    · rw [c4 1 ⟨hs2.2.le, le_rfl⟩]
      exact h4 (Or.inr ⟨1, ⟨hs1, le_rfl⟩, rfl⟩)
  have hu0 : u₀ ∈ Icc s₂ 1 := ⟨hs2τ.le.trans hτu, R.time.2.le⟩
  have hlu : lam u₀ = β u₀ := c4 u₀ hu0
  refine ⟨lam, u₀, al, c1, c2, c3.trans hγ0, hin, R.time, ?_, R.first, R.last, R.mono, fun i hi u hu z hz hzu => ?_, hbad⟩
  · refine soak _ (convex_ball _ _).isPreconnected (fun y hy => ?_) ⟨_, mem_ball_self hc₀0, hin u₀ ⟨R.time.1, R.time.2.le⟩⟩
    rw [mem_ball, dist_eq_norm, hlu] at hy
    refine ⟨⟨u₀, Ioo_subset_Icc_self R.time, hy.trans_le (min_le_right _ _)⟩, fun h => ?_⟩
    rw [hγI] at h
    obtain ⟨p, hp, e⟩ := h
    have h3 := hoff u₀ ⟨hsτ.trans hτu, R.time.2.le⟩ p hp
    rw [e] at h3
    linarith [hy.trans_le (min_le_left (g / 2) m)]
  · have hi1 : i + 1 < N := by omega
    have hu1 : u ≤ 1 := by
      have hle : ∀ m j, j + m = N - 1 → al j ≤ u₀ := by
        intro m
        induction m with
        | zero => intro j hj; rw [Nat.add_zero] at hj; rw [hj]; exact R.last.le
        | succ m ih => exact fun j hj => (R.mono j (by omega)).trans (ih (j + 1) (by omega))
      exact (hu.2.trans (hle (N - 1 - (i + 1)) (i + 1) (by omega))).trans R.time.2.le
    have h0 := R.nonneg i (by omega)
    rcases le_or_gt s₂ u with h | h
    · rw [c4 u ⟨h, hu1⟩] at hzu
      exact R.patches i hi u hu z hz (by linarith)
    · have h3 : al i = 0 := hτ2 i (by omega) (hu.1.trans_lt (h.trans hs2τ))
      refine R.patches i hi 0 ⟨h3.le, h0.trans (hu.1.trans hu.2)⟩ z hz ?_
      have h4 := early u ⟨h0.trans hu.1, h.le⟩
      have := norm_sub_le_norm_sub_add_norm_sub (mob I z) (lam u) (β 0)
      linarith

end IGBlueprint.Lib.N11_4Rdp
