import IGBlueprint.Lib.N11_4RmtCor
import IGBlueprint.Lib.N11_4AvcBas
import IGBlueprint.Lib.N11_4SdoTxt

/-! # Node 11.4, the walk side: two chords whose cuts match in a window agree on the pieces of the window

`Cutv d F P W a b Z` is `N11_4Rmt.Cutd` for a walk: `W` is the wall, all clauses about the line are asked in the window `Z` only, and the readings are `a` off the wall, `b` along
the wall and nothing where the chart runs along the path. Taken over from `N11_4SdaCut` (`Cutw`), with the weaker clause `path`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Sdo

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdr IGBlueprint.Lib.N11_4Rmt
open IGBlueprint.Lib.N11_4Rmt.Cutd (Chg Chg.near cum_near ray_opp_opp)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

structure Cutv (d : ChordData) (F : Side → Set Sph) (P : Curve) (W : Set Sph) (a b : Side → ℝ) (Z : Set Sph) : Prop where
  good : d.good
  closed : ∀ s, IsClosed (F s)
  region : IsComp (half \ ((⋃ t, F t) ∪ P.trace)) d.region
  banks : ∀ s, bank d.f s ⊆ F s ∪ P.trace
  tip : d.f (pt 0) ∈ P.trace
  goal : d.f pole ∉ Z
  apart : ∀ s, ∀ p ∈ Z, p ∈ F s → p ∉ F s.opp
  order : ∀ s : Side, ∀ u ∈ s.ray, ∀ v ∈ s.ray, |v| < |u| → d.f (realPt u) ∈ Z → ∀ τ σ : unitInterval,
    d.f (realPt u) = P.rep τ → d.f (realPt v) = P.rep σ → τ ≤ σ
  off : ∀ t : Side, ∀ v ∈ t.ray, d.f (realPt v) ∈ Z → d.f (realPt v) ∉ P.trace → d.f (realPt v) ∉ W → d.w.cum t |v| = a t
  wall : ∀ t : Side, ∀ v ∈ t.ray, d.f (realPt v) ∈ Z → d.f (realPt v) ∉ P.trace → (∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ W) → d.w.cum t |v| = b t
  path : ∀ t : Side, ∀ v ∈ t.ray, d.f (realPt v) ∈ Z → (∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ P.trace) → d.f (realPt v) ∉ W → d.w.cum t |v| = 0
  thin : ∀ x y : ℝ, x < y → (∀ v ∈ Ioo x y, d.f (realPt v) ∈ Z) → ∃ v ∈ Ioo x y, d.f (realPt v) ∉ P.trace ∨ d.f (realPt v) ∉ W

namespace Cutv
variable {d d' : ChordData} {F F' : Side → Set Sph} {P P' : Curve} {W : Set Sph} {a b : Side → ℝ} {Z : Set Sph}

theorem region_sub (h : Cutv d F P W a b Z) : d.region ⊆ half \ ((⋃ t, F t) ∪ P.trace) := by
  obtain ⟨z, -, e⟩ := h.region
  rw [e]; exact connectedComponentIn_subset _ _

theorem val (h : Cutv d F P W a b Z) (t : ℝ) : d.f (realPt t) ∈ (⋃ t, F t) ∪ P.trace := by
  rcases lt_trichotomy t 0 with h1 | rfl | h1
  · exact (h.banks .left (mem_image_of_mem _ ⟨t, by simpa [Side.ray, Side.sign] using h1, rfl⟩)).imp (fun h => mem_iUnion.2 ⟨_, h⟩) id
  · exact Or.inr (by simpa [realPt] using h.tip)
  · exact (h.banks .right (mem_image_of_mem _ ⟨t, by simpa [Side.ray, Side.sign] using h1, rfl⟩)).imp (fun h => mem_iUnion.2 ⟨_, h⟩) id

theorem flank_of (h : Cutv d F P W a b Z) {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hp : d.f (realPt t) ∉ P.trace) : d.f (realPt t) ∈ F s :=
  (h.banks s (mem_image_of_mem _ ⟨t, ht, rfl⟩)).resolve_right hp

theorem path_of (h : Cutv d F P W a b Z) {t : ℝ} (hp : d.f (realPt t) ∉ ⋃ t, F t) : d.f (realPt t) ∈ P.trace :=
  (h.val t).resolve_left hp

theorem flanks_closed (h : Cutv d F P W a b Z) : IsClosed (⋃ t, F t) := isClosed_iUnion_of_finite h.closed

theorem fcont (h : Cutv d F P W a b Z) : Continuous fun t : ℝ => d.f (realPt t) := line_cont h.good.2.1

theorem piece_sub (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    {q : Sph} (hq : q ∈ d.region) (hq' : q ∈ d'.region) : piece d Z q ⊆ piece d' Z q := by
  by_cases hZ : q ∈ Z
  swap
  · rw [piece, connectedComponentIn_eq_empty fun h => hZ h.2]; exact empty_subset _
  have k1 : IsPreconnected (piece d Z q) := isPreconnected_connectedComponentIn
  have k2 : q ∈ piece d Z q := mem_connectedComponentIn ⟨hq, hZ⟩
  have k3 : piece d Z q ⊆ d.region ∩ Z := connectedComponentIn_subset _ _
  refine k1.subset_connectedComponentIn k2 fun p hp => ⟨?_, (k3 hp).2⟩
  obtain ⟨z, -, e⟩ := h'.region
  have k4 : piece d Z q ⊆ half \ ((⋃ t, F' t) ∪ P'.trace) := by
    intro p hp
    obtain ⟨a1, a2⟩ := k3 hp
    obtain ⟨b1, b2⟩ := h.region_sub a1
    refine ⟨b1, fun c => b2 ?_⟩
    rcases c with c | c
    · obtain ⟨t, c⟩ := mem_iUnion.1 c
      exact Or.inl (mem_iUnion.2 ⟨t, (hF t p a2).2 c⟩)
    · exact Or.inr (N11_4Rdp.trace_match hP c a2)
  have k5 := hq'
  rw [e] at k5 ⊢
  rw [connectedComponentIn_eq k5]
  exact k1.subset_connectedComponentIn k2 k4 hp

variable {I : Set ℝ} {T : ℝ → ℝ}

/-- The side is kept: a point which changes the side is on the path, as the flanks are apart, and so are its neighbours; but the path is met in its own order. -/
theorem pure_side (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) {s : Side} {t : ℝ} (ht : t ∈ I) (hts : t ∈ s.ray) : T t ∉ s.opp.ray := by
  intro hT
  have onP : ∀ u ∈ I, u ∈ s.ray → T u ∈ s.opp.ray → d.f (realPt u) ∈ P.trace := by
    intro u hu hus hTu
    by_contra hp
    have h2 : d'.f (realPt (T u)) ∉ P'.trace := fun h2 => hp (N11_4Rdp.trace_match hP (c.eq u hu ▸ h2) (c.mem u hu))
    have h3 := h'.flank_of hTu h2
    rw [c.eq u hu] at h3
    exact h.apart s _ (c.mem u hu) (h.flank_of hus hp) ((hF s.opp _ (c.mem u hu)).2 h3)
  have k : ∀ᶠ u in 𝓝 t, (u ∈ I ∧ T u ∈ s.opp.ray) ∧ u ∈ s.ray := (c.near ht (ray_open _) hT).and ((ray_open s).eventually_mem hts)
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 k
  obtain ⟨u, hu, hne⟩ := fibre_no_interval h.good.2.1 h.good.2.2 (d.f (realPt t)) (x₀ := t + s.sign * (ρ / 2)) (half_pos hρ)
  obtain ⟨u1, u2⟩ := beside hu
  obtain ⟨⟨k1, k2⟩, k3⟩ := k (by rwa [Real.dist_eq])
  obtain ⟨τ, hτ, e1⟩ := onP t ht hts hT
  obtain ⟨σ, hσ, e2⟩ := onP u k1 k3 k2
  rw [CurveMeas.run_rep _ hτ] at e1
  rw [CurveMeas.run_rep _ hσ] at e2
  obtain ⟨o, ho⟩ := hP
  have m1 := ho ⟨τ, hτ⟩ (Or.inl (e1 ▸ c.mem t ht))
  have m2 := ho ⟨σ, hσ⟩ (Or.inl (e2 ▸ c.mem u k1))
  have o1 := h.order s u k3 t hts (by rw [abs_ray k3, abs_ray hts]; exact u1) (c.mem u k1) ⟨σ, hσ⟩ ⟨τ, hτ⟩ e2.symm e1.symm
  have hTT : T u ≠ T t := fun e => hne (by rw [← c.eq u k1, e, c.eq t ht])
  have o2 : |T u| < |T t| := by
    rw [abs_ray k2, abs_ray hT, opp_sign]
    have h1 := side_mono c.mono s ht k1 u1.le
    have h2 : s.sign * T t ≠ s.sign * T u := fun e => hTT (by
      have := congrArg (s.sign * ·) e
      simp only [← mul_assoc, sign_sq, one_mul] at this
      exact this.symm)
    have := lt_of_le_of_ne h1 h2
    linarith
  have o3 := h'.order s.opp (T t) hT (T u) k2 o2 (by rw [c.eq t ht]; exact c.mem t ht) (o ⟨τ, hτ⟩) (o ⟨σ, hσ⟩)
    (by rw [c.eq t ht, ← e1, m1]) (by rw [c.eq u k1, ← e2, m2])
  have o4 := le_antisymm o1 (o.le_iff_le.1 o3)
  exact hne (by rw [← e2, ← e1, o4])

theorem keep_side (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) {s : Side} {t : ℝ} (ht : t ∈ I) (hts : t ∈ s.ray) : T t ∈ s.ray := by
  by_contra hT
  have hT : s.sign * T t ≤ 0 := not_lt.1 hT
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 ((c.op.eventually_mem ht).and ((ray_open s).eventually_mem hts) : ∀ᶠ u in 𝓝 t, u ∈ I ∧ u ∈ s.ray)
  obtain ⟨u, hu, hne⟩ := fibre_no_interval h.good.2.1 h.good.2.2 (d'.f (realPt 0)) (x₀ := t + s.opp.sign * (ρ / 2)) (half_pos hρ)
  obtain ⟨u1, u2⟩ := beside hu
  obtain ⟨k1, k2⟩ := k (by rwa [Real.dist_eq])
  rw [opp_sign] at u1
  have h1 := side_mono c.mono s k1 ht (by linarith)
  have h2 : T u ≠ 0 := fun e => hne (by rw [← c.eq u k1, e])
  exact pure_side h h' hF hP c k1 k2 (opp_mem.2 (lt_of_le_of_ne (h1.trans hT) (mul_ne_zero (by cases s <;> simp [Side.sign]) h2)))

theorem keep_zero (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) (ht : (0 : ℝ) ∈ I) : T 0 = 0 := by
  by_contra hne
  obtain ⟨s, hs⟩ : ∃ s : Side, T 0 ∈ s.ray := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h1⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h1⟩
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 (c.near ht (ray_open _) hs)
  obtain ⟨u1, u2⟩ := beside (s := s.opp) (t := 0) (ρ := ρ) (u := 0 + s.opp.sign * (ρ / 2)) ⟨by linarith, by linarith⟩
  obtain ⟨a1, a2⟩ := k (by rwa [Real.dist_eq])
  refine pure_side h h' hF hP c (s := s.opp) a1 (by rw [ray_mem]; simpa using u1) ?_
  rwa [ray_opp_opp]

/-- Where the first chart runs along a set `V`, so does the second one. -/
theorem keep_wall (h : Cutv d F P W a b Z) (c : Chg d d' Z I T) {V : Set Sph} {v : ℝ} (hv : v ∈ I) (hW : ∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ V) :
    ∀ᶠ w : ℝ in 𝓝 (T v), d'.f (realPt w) ∈ V := by
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 ((c.op.eventually_mem hv).and hW)
  have hk : ∀ u ∈ Icc (v - ρ / 2) (v + ρ / 2), u ∈ I ∧ d.f (realPt u) ∈ V := fun u hu =>
    k (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hsub : Icc (v - ρ / 2) (v + ρ / 2) ⊆ I := fun u hu => (hk u hu).1
  have i1 : v - ρ / 2 ∈ Icc (v - ρ / 2) (v + ρ / 2) := ⟨le_rfl, by linarith⟩
  have i2 : v + ρ / 2 ∈ Icc (v - ρ / 2) (v + ρ / 2) := ⟨by linarith, le_rfl⟩
  have iv : v ∈ Icc (v - ρ / 2) (v + ρ / 2) := ⟨by linarith, by linarith⟩
  -- `T` is not constant on an interval
  have strict : ∀ x ∈ Icc (v - ρ / 2) (v + ρ / 2), ∀ y ∈ Icc (v - ρ / 2) (v + ρ / 2), x < y → T x < T y := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (c.mono (hsub hx) (hsub hy) hxy.le) fun e => ?_
    obtain ⟨u, hu, hne⟩ := fibre_no_interval h.good.2.1 h.good.2.2 (d.f (realPt x)) (x₀ := (x + y) / 2) (half_pos (sub_pos.2 hxy))
    have hu' : u ∈ Icc (v - ρ / 2) (v + ρ / 2) := ⟨by linarith [hu.1, hx.1], by linarith [hu.2, hy.2]⟩
    have e' : T u = T x := le_antisymm ((c.mono (hsub hu') (hsub hy) (by linarith [hu.2])).trans e.ge) (c.mono (hsub hx) (hsub hu') (by linarith [hu.1]))
    exact hne (by rw [← c.eq u (hsub hu'), e', c.eq x (hsub hx)])
  filter_upwards [Ioo_mem_nhds (strict _ i1 _ iv (by linarith)) (strict _ iv _ i2 (by linarith))] with w hw
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by linarith : v - ρ / 2 ≤ v + ρ / 2) (c.cont.mono hsub) ⟨hw.1.le, hw.2.le⟩
  rw [c.eq u (hsub hu)]
  exact (hk u hu).2

/-- In each interval there is a point where the readings are known. -/
theorem known (h : Cutv d F P W a b Z) {x y : ℝ} (hxy : x < y) (hZ : ∀ v ∈ Ioo x y, d.f (realPt v) ∈ Z) :
    ∃ v ∈ Ioo x y, (d.f (realPt v) ∉ P.trace ∧ (d.f (realPt v) ∉ W ∨ ∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ W)) ∨
      ((∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ P.trace) ∧ d.f (realPt v) ∉ W) := by
  by_cases hex : ∃ v ∈ Ioo x y, d.f (realPt v) ∉ P.trace
  swap
  · push Not at hex
    obtain ⟨v, hv, hp⟩ := h.thin x y hxy hZ
    exact ⟨v, hv, Or.inr ⟨(isOpen_Ioo.eventually_mem hv).mono hex, hp.resolve_left (not_not.2 (hex v hv))⟩⟩
  obtain ⟨v, hv, hP⟩ := hex
  by_cases hloc : ∀ᶠ u : ℝ in 𝓝 v, d.f (realPt u) ∈ W
  · exact ⟨v, hv, Or.inl ⟨hP, Or.inr hloc⟩⟩
  have hPc : IsClosed P.trace := N11_4Avc.trace_closed _
  have k : ∀ᶠ u : ℝ in 𝓝 v, u ∈ Ioo x y ∧ d.f (realPt u) ∉ P.trace :=
    (isOpen_Ioo.eventually_mem hv).and (h.fcont.continuousAt.preimage_mem_nhds (hPc.isOpen_compl.mem_nhds hP))
  obtain ⟨u, h1, h2, h3⟩ := ((Filter.not_eventually.1 hloc).and_eventually k).exists
  exact ⟨u, h2, Or.inl ⟨h3, Or.inl h1⟩⟩

theorem keep_cum (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) {s : Side} {t : ℝ} (ht : t ∈ I) (hts : t ∈ s.ray) : d.w.cum s |t| = d'.w.cum s |T t| := by
  obtain ⟨η, hη, k1⟩ := cum_near d.w s |t|
  obtain ⟨η', hη', k2⟩ := cum_near d'.w s |T t|
  have hTs := keep_side h h' hF hP c ht hts
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 (c.near ht (isOpen_lt (continuous_const.mul continuous_id) continuous_const) (O := {x | s.sign * x < |T t| + η'})
    (by show s.sign * T t < _; rw [abs_ray hTs]; linarith))
  have hm : 0 < min ρ η := lt_min hρ hη
  obtain ⟨v, hv, hp⟩ := h.known (x := t + s.sign * (min ρ η / 2) - min ρ η / 2) (y := t + s.sign * (min ρ η / 2) + min ρ η / 2) (by linarith)
    fun u hu => c.mem u (k (by rw [Real.dist_eq]; exact (beside hu).2.trans_le (min_le_left _ _))).1
  obtain ⟨u1, u2⟩ := beside hv
  obtain ⟨a1, a2⟩ := k (y := v) (by rw [Real.dist_eq]; exact u2.trans_le (min_le_left _ _))
  have hvs : v ∈ s.ray := (ray_mem.1 hts).trans u1
  have hTv := keep_side h h' hF hP c a1 hvs
  have e1 : d.w.cum s |v| = d.w.cum s |t| := k1 _ (by rw [abs_ray hts, abs_ray hvs]; exact u1.le) (by
    have := abs_sub_abs_le_abs_sub v t
    linarith [u2.trans_le (min_le_right ρ η)])
  have e2 : d'.w.cum s |T v| = d'.w.cum s |T t| := k2 _ (by rw [abs_ray hTs, abs_ray hTv]; exact side_mono c.mono s ht a1 u1.le) (by
    rw [abs_ray hTv]; exact a2)
  rw [← e1, ← e2]
  have hZ := c.mem v a1
  have ev := c.eq v a1
  have hZ' : d'.f (realPt (T v)) ∈ Z := ev ▸ hZ
  have tr : d'.f (realPt (T v)) ∈ P'.trace ↔ d.f (realPt v) ∈ P.trace := by
    rw [ev]
    exact ⟨fun q => N11_4Rdp.trace_match hP q hZ, fun q => N11_4Rdp.trace_match (N11_4Rdp.match_symm hP) q hZ⟩
  rcases hp with ⟨hp, hw | hw⟩ | ⟨hp, hw⟩
  · rw [h.off s v hvs hZ hp hw, h'.off s (T v) hTv hZ' (fun q => hp (tr.1 q)) (by rwa [ev])]
  · rw [h.wall s v hvs hZ hp hw, h'.wall s (T v) hTv hZ' (fun q => hp (tr.1 q)) (keep_wall h c a1 hw)]
  · have hp' : ∀ᶠ w : ℝ in 𝓝 (T v), d'.f (realPt w) ∈ P'.trace :=
      (keep_wall (V := P.trace ∩ Z) h c a1 (hp.and ((c.op.eventually_mem a1).mono fun u hu => c.mem u hu))).mono
        fun w hw => N11_4Rdp.trace_match (N11_4Rdp.match_symm hP) hw.1 hw.2
    rw [h.path s v hvs hZ hp hw, h'.path s (T v) hTv hZ' hp' (by rwa [ev])]

theorem matches_left (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hZc : IsClosed Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    {q : Sph} (hsub : piece d Z q ⊆ piece d' Z q) {u : Sph} (hu : u ∈ closure half \ half) (huZ : d.f u ∈ Z)
    (hev : ∀ᶠ z in 𝓝[half] u, d.f z ∈ piece d Z q) : d.matchesAt d' u := by
  rcases half_cases hu.1 with h1 | rfl | ⟨x, rfl⟩
  · exact absurd h1 hu.2
  · exact absurd huZ h.goal
  have hpc : piece d Z q ⊆ d.region ∩ Z := connectedComponentIn_subset _ _
  have hpc' : piece d' Z q ⊆ d'.region ∩ Z := connectedComponentIn_subset _ _
  -- the line near `x` stays in the window
  have hline : ∀ᶠ t in 𝓝 x, d.f (realPt t) ∈ Z := by
    obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1 hev
    have h1 : ∀ᶠ t in 𝓝 x, realPt t ∈ O := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)
    filter_upwards [h1] with t ht
    have h2 : Tendsto d.f (𝓝[half] (realPt t)) (𝓝 (d.f (realPt t))) := (h.good.2.1.2 _ (real_closed t)).mono_left (nhdsWithin_mono _ subset_closure)
    have : (𝓝[half] (realPt t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed t)
    refine hZc.mem_of_tendsto h2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ht), self_mem_nhdsWithin] with z h3 h4
    exact (hpc (hOs ⟨h3, h4⟩)).2
  have hb : ∀ᶠ t in 𝓝 x, d.f (realPt t) ∉ d'.region := by
    filter_upwards [hline] with t ht hr
    refine (h'.region_sub hr).2 ?_
    rcases h.val t with h1 | h1
    · obtain ⟨s, h1⟩ := mem_iUnion.1 h1
      exact Or.inl (mem_iUnion.2 ⟨s, (hF s _ ht).1 h1⟩)
    · exact Or.inr (N11_4Rdp.trace_match (N11_4Rdp.match_symm hP) h1 ht)
  obtain ⟨ε, hε, T, t1, t2, t3, t4⟩ := exists_line h'.good.2.1 h'.good.2.2 h.good.2.1 h.good.2.2 (hev.mono fun z hz => (hpc' (hsub hz)).1) hb
    fun e => h'.goal (e ▸ huZ)
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 hline
  set m := min ε δ
  have hm : 0 < m := lt_min hε hδ
  have hI : Ioo (x - m) (x + m) ⊆ Ioo (x - ε) (x + ε) := Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  have c : Chg d d' Z (Ioo (x - m) (x + m)) T := ⟨isOpen_Ioo, t1.mono hI, t2.mono hI, fun t ht => t3 t (hI ht), fun t ht =>
    h5 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩)⟩
  have hx : x ∈ Ioo (x - m) (x + m) := ⟨by linarith, by linarith⟩
  refine ⟨realPt (T x), ⟨real_closed _, real_not _⟩, (c.eq x hx).symm, ?_, t4⟩
  rcases lt_trichotomy x 0 with h1 | rfl | h1
  · have hs : x ∈ Side.left.ray := by simpa [Side.ray, Side.sign] using h1
    exact Or.inr (Or.inr ⟨.left, x, hs, T x, keep_side h h' hF hP c hx hs, rfl, rfl, keep_cum h h' hF hP c hx hs⟩)
  · exact Or.inr (Or.inl ⟨by simp [realPt], by rw [keep_zero h h' hF hP c hx]; simp [realPt]⟩)
  · have hs : x ∈ Side.right.ray := by simpa [Side.ray, Side.sign] using h1
    exact Or.inr (Or.inr ⟨.right, x, hs, T x, keep_side h h' hF hP c hx hs, rfl, rfl, keep_cum h h' hF hP c hx hs⟩)

/-- **Cuts which match in the window: the chords agree on the piece seen from a common point.** -/
theorem agreeAt (h : Cutv d F P W a b Z) (h' : Cutv d' F' P' W a b Z) (hZc : IsClosed Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    {q : Sph} (hq : q ∈ d.region) (hq' : q ∈ d'.region) : AgreeAt d d' Z q := by
  have hF' : ∀ s, ∀ p ∈ Z, p ∈ F' s ↔ p ∈ F s := fun s p hp => (hF s p hp).symm
  have hP' := N11_4Rdp.match_symm hP
  have h1 := piece_sub h h' hF hP hq hq'
  have h2 := piece_sub h' h hF' hP' hq' hq
  exact ⟨h1.antisymm h2, fun u hu hz he => matches_left h h' hZc hF hP h1 hu hz he, fun u hu hz he => matches_left h' h hZc hF' hP' h2 hu hz he⟩

end Cutv

end IGBlueprint.Lib.N11_4Sdo
