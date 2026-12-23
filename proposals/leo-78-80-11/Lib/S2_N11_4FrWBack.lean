import IGBlueprint.Lib.S2_N11_4FrWRear
import IGBlueprint.Lib.S2_N11_4FrWTip

/-!
# Node 11.4: a trail after one rear segment

`rear_joined`: the complement of what is left is locally connected near the route. `RearSet`: the numbers for one
route `β`. `rear_trail`: a crossing near the first one, with the route changed near the tip, has a trail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow

variable {d : ChordData} {st : Stage} {t : ℝ≥0} {K₁ Z : Set Sph} {k : Curve}

/-- A point of the line has norm one in the disc coordinate. -/
theorem dsc_one {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : 1 ≤ ‖mob I p‖ :=
  not_lt.1 fun h => hn (by
    rw [← Ez_mob I_im_pos hp, ← half_ball I_im_pos]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 h))

/-- **The complement of what is left, near a point away from `Z` and `K₁`.** -/
theorem rear_joined (hd : d.good) (hsl : SlitMap st t) (hcomp : IsComp (halfᶜ ∪ K₁)ᶜ d.region) (hK₁ : IsClosed K₁)
    (hkc : k.trace ⊆ ((st.segment t).map d.f).trace) (hcut : ((st.segment t).map d.f).trace ⊆ k.trace ∪ Z)
    (hkh : k.trace ⊆ closure half) {ε' ρ ℓ1 m0 ℓ : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (k.rep σ) (k.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (k.rep τ) (k.rep τ') < 2 * (ε' / 72))
    (L1 : ∀ p ∈ closure half, ∀ q ∈ closure half, ‖mob I p - mob I q‖ ≤ ℓ1 → sdist p q < ρ)
    (hsep : ∀ p ∈ k.trace, ‖mob I p‖ + m0 ≤ 1) (hℓ : 0 < ℓ) (k1 : 6 * ℓ ≤ ε') (k2 : ℓ ≤ ℓ1 / 2) (k3 : ℓ ≤ 1 / 16)
    (k4 : 2 * ℓ < m0) {q : ℂ} (hfar : ∀ p ∈ closure half, p ∈ Z ∪ K₁ → ℓ < ‖mob I p - q‖) (hq : q ∈ dom d st t) :
    Joined (dom d st t) q ℓ ε' := by
  have hlh : left d st t ⊆ half := (left_sub hsl).trans hd.2.2
  have hdb : ∀ x ∈ dom d st t, ‖x‖ < 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact dsc_lt (hlh hp)
  have tri : ∀ {x x' : ℂ}, ‖x - q‖ ≤ ℓ → ‖x' - q‖ ≤ ℓ → ‖x - x'‖ ≤ 2 * ℓ := by
    intro x x' h h'
    have := norm_sub_le_norm_sub_add_norm_sub x q x'
    rw [norm_sub_rev q] at this
    linarith
  have mixed : ∀ p ∈ k.trace, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖mob I p - q‖ ≤ ℓ → ‖x - q‖ ≤ ℓ → False := by
    intro p hp x hx h h'
    have h1 := tri h' h
    have h2 := norm_sub_norm_le x (mob I p)
    linarith [hsep p hp]
  refine joined_of (G := mob I '' k.trace ∪ {x | 1 ≤ ‖x‖}) (dom_open hd hsl) hq (by linarith) ?_ ?_
  · intro x hx hxn hxq
    obtain ⟨p, hpc, rfl, hpcl, hpn⟩ := dom_edge hd hsl hx hxn
    have hno : p ∉ Z ∪ K₁ := fun h => not_lt.2 hxq (hfar p hpc h)
    by_cases hpr : p ∈ d.region
    · rcases hcut (left_edge hd hsl hpcl hpn hpr) with h | h
      · exact Or.inl ⟨p, h, rfl⟩
      · exact (hno (Or.inl h)).elim
    · have h1 := comp_edge (N17_2Far.isOpen_half.isClosed_compl.union hK₁).isOpen_compl hcomp
        (closure_mono (left_sub hsl) hpcl) hpr
      rcases not_not.1 h1 with h | h
      · exact Or.inr (dsc_one hpc h)
      · exact (hno (Or.inr h)).elim
  · rintro x (⟨p, hpk, rfl⟩ | hx1) x' (⟨p', hpk', rfl⟩ | hx1') hx hx'
    · obtain ⟨B, cB, pB, b1, b2, b3, b4⟩ := arc_join hkh hmod hpk hpk'
        (L1 p (hkh hpk) p' (hkh hpk') ((tri hx hx').trans (by linarith)))
      refine ⟨B, cB, pB, ?_, b1, b2, fun v hvB => ?_⟩
      · refine Disjoint.mono_left b3 (mob_disj hkh (hlh.trans subset_closure) ?_)
        have h5 := left_disj hd hsl
        exact (h5.mono_right hkc).symm
      · have h5 := b4 hvB
        rw [mem_closedBall, dist_eq_norm] at h5 ⊢
        have := norm_sub_le_norm_sub_add_norm_sub v (mob I p) q
        linarith
    · exact (mixed p hpk x' hx1' hx hx').elim
    · exact (mixed p' hpk' x hx1 hx' hx).elim
    · have hq' : 1 / 2 ≤ ‖q‖ := by
        have h1 := norm_sub_norm_le x q
        have h2 : (1:ℝ) ≤ ‖x‖ := hx1
        linarith
      obtain ⟨B, c, p, m, m', o, sub⟩ := join_out hℓ k3 (hdb q hq) hq' hx1 hx1' hx hx'
      exact ⟨B, c, p, disjoint_left.2 fun y hy hD => absurd (hdb y hD) (not_lt.2 (o y hy)), m, m',
        sub.trans (closedBall_subset_closedBall k1)⟩

/-- The numbers for one route `β` (in the disc coordinate) in the tube `T`. -/
structure RearSet (d : ChordData) (T : Tube) (K₁ Z : Set Sph) (β : ℝ → ℂ) (al : ℕ → ℝ) (M : Side → ℝ)
    (cb ℓ ε' ε κ m1 m2 : ℝ) : Prop where
  comp : IsComp (halfᶜ ∪ K₁)ᶜ d.region
  closed : IsClosed K₁
  path : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  inside : ∀ u ∈ Ico (0:ℝ) 1, β u ∈ mob I '' d.region
  finish : β 1 = mob I (d.f pole)
  far : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, p ∈ Z ∪ K₁ → m1 ≤ ‖mob I p - β u‖
  room : ball (β 0) m2 ⊆ mob I '' d.region
  base : ball (β (1 / 2)) cb ⊆ mob I '' d.region
  baseZ : ∀ p ∈ closure half, p ∈ Z → cb ≤ ‖mob I p - β (1 / 2)‖
  division : T.division al
  patches : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - β u‖ ≤ ε + 2 * κ → z ∈ T.patch i
  early : ∀ v ∈ Icc (0:ℝ) 1, β v ∈ ball (β 0) (2 * κ) → v < 1 / 2 ∧ ∀ i < T.n, al i ≤ v → al i = 0
  far_mark : ∀ s : Side, ε < ‖β 1 - mob I (d.f (realPt (s.sign * M s)))‖
  goal_inj : ∀ v ∈ closure half, d.f v = d.f pole → v = pole
  pos : 0 < κ
  n1 : ℓ + 2 * κ < m1
  n2 : ε + 2 * κ < m2
  n0 : 0 ≤ ε

/-- **A trail after one rear segment.** -/
theorem rear_trail {T : Tube} {β : ℝ → ℂ} {al : ℕ → ℝ} {m M : Side → ℝ} {cb ℓ ε' ε κ m1 m2 : ℝ}
    (R : RearSet d T K₁ Z β al M cb ℓ ε' ε κ m1 m2) (hd : d.good) (hcb : 0 < cb) (hsl : SlitMap st t) (hst : Continuous st.W)
    {r : Side → ℝ} (hword : ∃ p q : Side → ℝ, ∀ s, d.w.atSide s = [(0, p s), (s.sign * m s, q s)] ∧ p s + q s = r s)
    (hm : ∀ s, 0 < m s ∧ m s < M s)
    (hkc : k.trace ⊆ ((st.segment t).map d.f).trace) (hcut : ((st.segment t).map d.f).trace ⊆ k.trace ∪ Z)
    (hkf : k.start = ((st.segment t).map d.f).finish) (hks : k.Simple) (hkh : k.trace ⊆ closure half)
    (htinj : ∀ v ∈ closure half, d.f v = k.start → ∀ v' ∈ closure half, d.f v' = k.start → v = v')
    (halive : ∀ s : Side, ∀ y : ℝ, M s ≤ y → realPt (s.sign * y) ∉ (st.segment t).trace)
    {ρ ℓ1 m0 κ₁ s s₁ : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (k.rep σ) (k.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (k.rep τ) (k.rep τ') < 2 * (ε' / 72))
    (L1 : ∀ p ∈ closure half, ∀ q ∈ closure half, ‖mob I p - mob I q‖ ≤ ℓ1 → sdist p q < ρ)
    (hsep : ∀ p ∈ k.trace, ‖mob I p‖ + m0 ≤ 1) (hℓ : 0 < ℓ) (k1 : 6 * ℓ ≤ ε') (k2 : ℓ ≤ ℓ1 / 2) (k3 : ℓ ≤ 1 / 16)
    (k4 : 2 * ℓ < m0) (hκ₁ : 0 < κ₁) (hκ₁κ : κ₁ ≤ κ) (hs : s ∈ Icc (0:ℝ) 1)
    (h1 : ∀ u ∈ Icc 0 s, ‖dpath k u - dpath k 0‖ < κ) (h2 : ∀ u ∈ Icc s 1, κ₁ ≤ ‖dpath k u - dpath k 0‖)
    (hs0 : 0 < s₁) (hs1 : s₁ ≤ 1) (hs₁ : β s₁ ∈ ball (dpath k 0) κ₁) (hnear : ‖dpath k 0 - β 0‖ < κ)
    (hoff : ∀ u ∈ Icc s₁ 1, ∀ p ∈ k.trace, mob I p ≠ β u) (hbase : ∀ p ∈ k.trace, cb ≤ ‖mob I p - β (1 / 2)‖) :
    ∃ lam : ℝ → ℂ, Trail cb ℓ ε' ε T d r st t m M lam al := by
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hκ := R.pos
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have hpoleh : pole ∉ half := fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e
  have hline : ∀ x : ℝ, realPt x ∈ closure half ∧ realPt x ∉ half := fun x =>
    ⟨mem_closure_pt.2 (by simp), fun h => by
      have := mem_half.1 h
      simp at this⟩
  have hγ0 : dpath k 0 = mob I k.start := rfl
  have hγI := dpath_image k
  have hcuth : ((st.segment t).map d.f).trace ⊆ closure half := by
    rw [cut_trace hd hsl]
    rintro _ ⟨p, hp, rfl⟩
    exact f_closure hd (seg_sub hsl hp)
  have hbig : ball (dpath k 0) κ ⊆ ball (β 0) (2 * κ) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub x (dpath k 0) (β 0)
    linarith
  have hbr : ball (dpath k 0) κ ⊆ mob I '' d.region := fun x hx => R.room (by
    have := hbig hx
    rw [mem_ball] at this ⊢
    linarith [R.n2, R.n0])
  -- the tip
  have htipc : pt (st.η t) ∈ closure half := by
    rw [← seg_finish hsl.1 hsl.2.1]
    exact seg_sub hsl ⟨1, unitInterval.one_mem, rfl⟩
  have hdtip : d.f (pt (st.η t)) = k.start := by
    rw [hkf, ← seg_finish hsl.1 hsl.2.1]
    exact (N15_4Fin.finish_map_on hd.2.1.2 (seg_sub hsl)).symm
  have hkr : k.start ∈ d.region := by
    obtain ⟨p, hp, e⟩ := hbr (mem_ball_self hκ)
    rw [hγ0] at e
    have e1 : p = k.start := dsc_inj (subset_closure (hd.2.2 hp)) (hkh ⟨0, i0, rfl⟩) e
    exact e1 ▸ hp
  have htip : pt (st.η t) ∈ half := by
    by_contra h
    exact bd_off hd htipc h (hdtip ▸ hkr)
  have hout : ∀ p ∈ closure half, d.f p ∉ d.region → ε < ‖dpath k 0 - mob I (d.f p)‖ := by
    intro p hp hn
    by_contra hcon
    have h3 : mob I (d.f p) ∈ ball (β 0) m2 := by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (mob I (d.f p)) (dpath k 0) (β 0)
      rw [norm_sub_rev (mob I (d.f p)) (dpath k 0)] at this
      linarith [R.n2, not_lt.1 hcon]
    obtain ⟨p', hp', e⟩ := R.room h3
    exact hn (dsc_inj (subset_closure (hd.2.2 hp')) (f_closure hd hp) e ▸ hp')
  have hdomc : Disjoint (dom d st t) (mob I '' ((st.segment t).map d.f).trace) :=
    mob_disj ((left_sub hsl).trans (hd.2.2.trans subset_closure)) hcuth (left_disj hd hsl)
  have hγc : dpath k '' Icc 0 1 ⊆ mob I '' ((st.segment t).map d.f).trace := hγI ▸ image_mono hkc
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := access hd hsl htip hκ₁
  have a3' : α 0 = dpath k 0 := by rw [a3, hdtip, hγ0]
  rw [a3'] at a5
  obtain ⟨lam, s₂, Q, hs2, c1, c2, c3, c4, c5, q1, q2, q3, q4, q5⟩ := tip_route (dpath_cont hkh) (dpath_inj hkh hks) hs
    hκ₁κ h1 h2 a1 a2 a3' (fun u hu h => disjoint_left.1 hdomc (a4 u hu) (hγc h)) a5 hs0 hs1
    (R.path.mono (Icc_subset_Icc_left hs0.le)) (R.inj.mono (Icc_subset_Icc_left hs0.le)) hs₁
    (fun u hu h => by
      rw [hγI] at h
      obtain ⟨p, hp, e⟩ := h
      exact hoff u hu p hp e)
    (fun h => by have := (R.early 1 i1 (hbig h)).1; norm_num at this)
  have hs20 : 0 < s₂ := hs0.trans_le hs2.1
  have hs2m : s₂ ∈ Icc (0:ℝ) 1 := ⟨hs20.le, hs2.2.le⟩
  have hball2 : β s₂ ∈ ball (β 0) (2 * κ) := by
    rw [← c4 s₂ ⟨le_rfl, hs2.2.le⟩]
    exact hbig (c5 s₂ ⟨hs20.le, le_rfl⟩)
  obtain ⟨hs2h, hs2a⟩ := R.early s₂ hs2m hball2
  -- away from `Z` and `K₁`
  have hfarB : ∀ x ∈ ball (dpath k 0) κ, ∀ p ∈ closure half, p ∈ Z ∪ K₁ → ℓ < ‖mob I p - x‖ := by
    intro x hx p hp hpZ
    have h3 := R.far 0 i0 p hp hpZ
    have h4 := hbig hx
    rw [mem_ball, dist_eq_norm] at h4
    have := norm_sub_le_norm_sub_add_norm_sub (mob I p) x (β 0)
    linarith [R.n1]
  have hfarβ : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, p ∈ Z ∪ K₁ → ℓ < ‖mob I p - β u‖ := fun u hu p hp hpZ => by
    linarith [R.far u hu p hp hpZ, R.n1]
  have hQd : Q ⊆ dom d st t := by
    refine dom_absorb hd hsl q1 ?_ ?_ ⟨α 1, q2, a4 1 ⟨one_pos, le_rfl⟩⟩
    · intro x hx
      rcases q5 hx with h | ⟨u, hu, rfl⟩
      · exact hbr h
      · exact R.inside u ⟨hs0.le.trans hu.1, hu.2⟩
    · refine disjoint_left.2 ?_
      rintro x hx ⟨p, hp, rfl⟩
      rcases hcut hp with h | h
      · exact disjoint_left.1 q4 hx (hγI ▸ mem_image_of_mem _ h)
      · rcases q5 hx with h' | ⟨u, hu, e⟩
        · have := hfarB _ h' p (hcuth hp) (Or.inl h)
          rw [sub_self, norm_zero] at this
          linarith
        · have := hfarβ u ⟨hs0.le.trans hu.1, hu.2.le⟩ p (hcuth hp) (Or.inl h)
          rw [e, sub_self, norm_zero] at this
          linarith
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ dom d st t := fun u hu => hQd (q3 u hu)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlh : lam (1 / 2) = β (1 / 2) := c4 _ ⟨hs2h.le, by norm_num⟩
  have hl1 : lam 1 = β 1 := c4 1 ⟨hs2.2.le, le_rfl⟩
  refine ⟨lam, hd, hsl, Or.inl hst, hword, hm, htip, fun v hv e => ?_, R.goal_inj, c1, c2, by rw [c3, hdtip, hγ0],
    hl1.trans R.finish, hin, fun u hu => ?_, ⟨1 / 2, hhalf, ?_⟩, ?_, fun x => ?_, fun σ => ?_, halive, R.division, ?_⟩
  · exact htinj v hv (e.trans hdtip) _ htipc hdtip
  · refine rear_joined hd hsl R.comp R.closed hkc hcut hkh hmod L1 hsep hℓ k1 k2 k3 k4 ?_ (hin u hu)
    rcases le_or_gt u s₂ with h | h
    · exact hfarB _ (c5 u ⟨hu.1.le, h⟩)
    · rw [c4 u ⟨h.le, hu.2.le⟩]
      exact hfarβ u ⟨hu.1.le, hu.2.le⟩
  · rw [hlh]
    refine dom_absorb hd hsl (convex_ball _ _).isPreconnected R.base ?_ ⟨β (1 / 2), mem_ball_self hcb, hlh ▸ hin _ hhalf⟩
    refine disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    rw [mem_ball, dist_eq_norm] at hx
    rcases hcut hp with h | h
    · exact not_lt.2 (hbase p h) hx
    · exact not_lt.2 (R.baseZ p (hcuth hp) h) hx
  · rw [c3, hl1, R.finish]
    exact hout _ hpole (bd_off hd hpole hpoleh)
  · rw [c3]
    exact hout _ (hline x).1 (bd_off hd (hline x).1 (hline x).2)
  · rw [hl1]
    exact R.far_mark σ
  · intro i hi u hu z hz hzu
    rcases le_or_gt s₂ u with h | h
    · have hu1 : u ≤ 1 := hu.2.trans (div_mem R.division (i + 1) hi).2
      rw [c4 u ⟨h, hu1⟩] at hzu
      exact R.patches i hi u hu z hz (by linarith)
    · have h0 := (div_mem R.division i hi.le).1
      have h3 := hs2a i hi (hu.1.trans h.le)
      have h4 := hbig (c5 u ⟨h0.trans hu.1, h.le⟩)
      rw [mem_ball, dist_eq_norm] at h4
      refine R.patches i hi 0 ⟨h3.le, h0.trans (hu.1.trans hu.2)⟩ z hz ?_
      have := norm_sub_le_norm_sub_add_norm_sub (mob I z) (lam u) (β 0)
      linarith

end IGBlueprint.Lib.N11_4FrW
