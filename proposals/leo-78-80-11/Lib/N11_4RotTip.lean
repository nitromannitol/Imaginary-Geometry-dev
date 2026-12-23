import IGBlueprint.Lib.N11_4RotRte
import IGBlueprint.Lib.N11_4RotChd

/-!
# Node 11.4, `TrackStep`: the path of one chord whose crossing is near a given one

`Pre`: a path from the tip with the margins `c₀`, `ε`, `m`; it is a `Track` but for the clause on the complement of the region (`Joined`).
`pre_near`: near one crossing the margins do not depend on the chord. The path starts with a short arc from the tip; then
it follows the route of the given crossing (`N11_4FrW.tip_route`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rot

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.N11_4F (arrCut)

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- A path from the tip with margins. -/
structure Pre (J : Junction) (κ : Shape) (x : ArrChord) (c₀ ε m : ℝ) (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) : Prop where
  path : ContinuousOn lam (Icc 0 1)
  inj : InjOn lam (Icc 0 1)
  start : lam 0 = mob I ((x.zoomed J κ).f (pt 0))
  inside : ∀ u ∈ Ioc (0:ℝ) 1, lam u ∈ mob I '' (x.zoomed J κ).region
  time : u₀ ∈ Ioo (0:ℝ) 1
  base : ball (lam u₀) c₀ ⊆ mob I '' (x.zoomed J κ).region
  first : al 0 = 0
  last : al ((J.box κ).X.broad.n - 1) = u₀
  mono : ∀ i < (J.box κ).X.broad.n - 1, al i ≤ al (i + 1)
  patches : ∀ i < (J.box κ).X.broad.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - lam u‖ ≤ ε →
    z ∈ (J.box κ).X.broad.patch i
  bad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, Bad J κ p → m < ‖mob I p - lam u‖

theorem Pre.anti {c₀ ε m c₀' ε' m' : ℝ} {lam : ℝ → ℂ} {u₀ : ℝ} {al : ℕ → ℝ} (h : Pre J κ x c₀ ε m lam u₀ al) (h1 : c₀' ≤ c₀)
    (h2 : ε' ≤ ε) (h3 : m' ≤ m) : Pre J κ x c₀' ε' m' lam u₀ al :=
  { h with
    base := (ball_subset_ball h1).trans h.base
    patches := fun i hi u hu z hz hzu => h.patches i hi u hu z hz (hzu.trans h2)
    bad := fun u hu p hp hb => h3.trans_lt (h.bad u hu p hp hb) }

/-- A point of the disc whose distance from all points of the line is more than `m` has its `m`-ball in the disc. -/
theorem disc_room {b : ℂ} {m : ℝ} (hb : ‖b‖ < 1) (h : ∀ p ∈ closure half, p ∉ half → m < ‖mob I p - b‖) {a : ℂ} (ha : ‖a - b‖ < m) :
    ‖a‖ < 1 := by
  have key : ∀ y : ℂ, ‖y‖ = 1 → m < ‖y - b‖ := fun y hy => by
    have h1 := h (Ez I y) (Ez_mem I_im_pos.le hy.le) fun h2 => by
      have h3 := dsc_lt h2
      rw [mob_Ez I_im_pos, hy] at h3
      exact lt_irrefl _ h3
    rwa [mob_Ez I_im_pos] at h1
  have h1 : m ≤ 1 - ‖b‖ := by
    by_cases h0 : b = 0
    · have := key 1 (by simp)
      rw [h0] at this ⊢
      simp only [sub_zero, norm_one, norm_zero] at this ⊢
      exact this.le
    · have hn : 0 < ‖b‖ := norm_pos_iff.2 h0
      have h2 := key (((‖b‖⁻¹ : ℝ) : ℂ) * b) (by
        rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      have h3 : ((‖b‖⁻¹ : ℝ) : ℂ) * b - b = ((‖b‖⁻¹ - 1 : ℝ) : ℂ) * b := by push_cast; ring
      have h4 : 0 ≤ ‖b‖⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hn).2 hb.le)
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg h4, sub_mul, inv_mul_cancel₀ hn.ne', one_mul] at h2
      exact h2.le
  have := norm_sub_norm_le a b
  linarith

/-- **The path of a chord near a given crossing.** -/
theorem pre_near (hs : R11w.Rom.Site J κ) {x₀ : Curve} (hx : x₀ ∈ (J.box κ).F.K) :
    ∃ η c₀ ε m : ℝ, 0 < η ∧ 0 < c₀ ∧ 0 < ε ∧ 0 < m ∧ ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J κ r N₀ B₀ →
      LongFlanks J κ x → x₀.fd (crs J κ x) < η → ∃ (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ), Pre J κ x c₀ ε m lam u₀ al := by
  obtain ⟨hlab, -, -, -⟩ := site_box hs
  have hv := hlab.valid
  obtain ⟨β, u₀, al, e, m, he, hm, R⟩ := rt_exists hs hx
  have hn2 := (site_tube hs).1
  set N := (J.box κ).X.broad.n with hN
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
  refine ⟨η, c₀, ε, m / 2, hη0, hc₀0, hε0, by positivity, fun r N₀ B₀ x ok hlong hxk => ?_⟩
  set k := crs J κ x with hk
  have hkK : k ∈ (J.box κ).F.K := ok.crossing
  have hkh := (cross_half hv hkK).trans subset_closure
  obtain ⟨n1, n2⟩ := curve_near hxk
  have hγ0 : dpath k 0 = mob I ((x.zoomed J κ).f (pt 0)) := congrArg (mob I) (crs_start hs ok)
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
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := tip_arc ok hκ₁
  have a3' : α 0 = dpath k 0 := a3.trans hγ0.symm
  rw [a3'] at a5
  have hreg := region_off ok
  have hrh : (x.zoomed J κ).region ⊆ half := ok.good.2.2
  have hDk : ∀ y ∈ mob I '' (x.zoomed J κ).region, y ∉ dpath k '' Icc 0 1 := by
    rintro _ ⟨p, hp, rfl⟩ h
    rw [hγI] at h
    obtain ⟨q, hq, e⟩ := h
    have h3 := dsc_inj (hkh hq) (subset_closure (hrh hp)) e
    exact hreg hp (crs_cut hs (h3 ▸ hq))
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
  have hbad : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, Bad J κ p → m / 2 < ‖mob I p - lam u‖ := by
    intro u hu p hp hb
    rcases le_total u s₂ with h | h
    · have h3 := R.bad 0 I0 p hp hb
      have h4 := early u ⟨hu.1, h⟩
      have := norm_sub_le_norm_sub_add_norm_sub (mob I p) (lam u) (β 0)
      linarith
    · rw [c4 u ⟨h, hu.2⟩]
      linarith [R.bad u hu p hp hb]
  -- a point near the route, off the crossing, is off the cut
  have free : ∀ v ∈ Icc (0:ℝ) 1, ∀ y : ℂ, ‖y - β v‖ < m → y ∉ dpath k '' Icc 0 1 → Ez I y ∈ (arrCut J κ x)ᶜ := by
    intro v hv y hy hyk h
    have h3 : ‖y‖ < 1 := disc_room (hβn v hv) (fun p hp hn => R.bad v hv p hp (Or.inl hn)) hy
    have h4 : Ez I y ∈ closure half := Ez_mem I_im_pos.le h3.le
    rcases cut_cases hs ok hlong h with h5 | h5
    · exact hyk (hγI ▸ ⟨_, h5, mob_Ez I_im_pos y⟩)
    · have h6 := R.bad v hv _ h4 h5
      rw [mob_Ez I_im_pos] at h6
      exact absurd hy (not_lt.2 h6.le)
  -- what is connected near the route is in the region
  have soak : ∀ A : Set ℂ, IsPreconnected A → (∀ y ∈ A, (∃ v ∈ Icc (0:ℝ) 1, ‖y - β v‖ < m) ∧ y ∉ dpath k '' Icc 0 1) →
      (A ∩ mob I '' (x.zoomed J κ).region).Nonempty → A ⊆ mob I '' (x.zoomed J κ).region := by
    rintro A hA h ⟨y, hy, p, hp, e⟩
    have h3 : Ez I '' A ⊆ (x.zoomed J κ).region := by
      refine absorb ok (hA.image _ (Ez_cont I_im_pos).continuousOn) ?_ ⟨p, ⟨y, hy, ?_⟩, hp⟩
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
  have hin : ∀ u ∈ Ioc (0:ℝ) 1, lam u ∈ mob I '' (x.zoomed J κ).region := by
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

end IGBlueprint.Lib.N11_4Rot
