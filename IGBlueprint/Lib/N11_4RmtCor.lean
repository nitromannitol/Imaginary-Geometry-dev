import IGBlueprint.Lib.N11_4RmtMap
import IGBlueprint.Lib.N11_4RdpAgr
import IGBlueprint.Lib.N11_4RdrDefs

/-!
# Node 11.4: two chords whose cuts match in a window agree on the pieces of the window

`Cutd d F P r Z`: the chord `d` lives beyond the two flanks `F` and the path `P`; the flanks are apart in the window `Z`, and along each half of the line the path
is met in its own order. `Cutd.agreeAt`: if the cuts match in `Z`, the two chords agree on the piece seen from a common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

structure Cutd (d : ChordData) (F : Side → Set Sph) (P : Curve) (r : Side → ℝ) (Z : Set Sph) : Prop where
  good : d.good
  closed : ∀ s, IsClosed (F s)
  region : IsComp (half \ ((⋃ t, F t) ∪ P.trace)) d.region
  banks : ∀ s, bank d.f s ⊆ F s ∪ P.trace
  tip : d.f (pt 0) ∈ P.trace
  goal : d.f pole ∉ Z
  apart : ∀ s, ∀ p ∈ Z, p ∈ F s → p ∉ F s.opp
  order : ∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, |b| < |a| → ∀ τ σ : unitInterval, d.f (realPt a) = P.rep τ → d.f (realPt b) = P.rep σ → τ ≤ σ
  flank : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∉ P.trace → d.w.cum s |u| = r s
  path : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∉ ⋃ t, F t → d.w.cum s |u| = 0
  thin : ∀ a b : ℝ, a < b → ∃ u ∈ Ioo a b, d.f (realPt u) ∉ P.trace ∨ d.f (realPt u) ∉ ⋃ t, F t

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem abs_ray {s : Side} {x : ℝ} (h : x ∈ s.ray) : |x| = s.sign * x := by
  cases s <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at h ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem ray_mem {s : Side} {x : ℝ} : x ∈ s.ray ↔ 0 < s.sign * x := Iff.rfl

theorem opp_mem {s : Side} {x : ℝ} : x ∈ s.opp.ray ↔ s.sign * x < 0 := by
  rw [ray_mem, opp_sign]; constructor <;> intro h <;> linarith

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem side_mono {T : ℝ → ℝ} {I : Set ℝ} (hm : MonotoneOn T I) (s : Side) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (h : s.sign * a ≤ s.sign * b) : s.sign * T a ≤ s.sign * T b := by
  cases s <;> simp only [Side.sign] at h ⊢
  · have := hm hb ha (by linarith); linarith
  · have := hm ha hb (by linarith); linarith

/-- A point of the interval beside `t`, in the direction `s`. -/
theorem beside {s : Side} {t ρ u : ℝ} (h : u ∈ Ioo (t + s.sign * (ρ / 2) - ρ / 2) (t + s.sign * (ρ / 2) + ρ / 2)) :
    s.sign * t < s.sign * u ∧ |u - t| < ρ := by
  cases s <;> simp only [Side.sign] at h ⊢
  · exact ⟨by linarith [h.2], abs_lt.2 ⟨by linarith [h.1], by linarith [h.2, h.1]⟩⟩
  · exact ⟨by linarith [h.1], abs_lt.2 ⟨by linarith [h.1, h.2], by linarith [h.2]⟩⟩

theorem line_cont {f : SphereMap} {V : Region} (hf : Extended f half V) : Continuous fun t : ℝ => f (realPt t) := by
  rw [← continuousOn_univ]
  exact hf.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun t _ => real_closed t

namespace Cutd
variable {d d' : ChordData} {F F' : Side → Set Sph} {P P' : Curve} {r : Side → ℝ} {Z : Set Sph}

theorem region_sub (h : Cutd d F P r Z) : d.region ⊆ half \ ((⋃ t, F t) ∪ P.trace) := by
  obtain ⟨z, -, e⟩ := h.region
  rw [e]; exact connectedComponentIn_subset _ _

theorem val (h : Cutd d F P r Z) (t : ℝ) : d.f (realPt t) ∈ (⋃ t, F t) ∪ P.trace := by
  rcases lt_trichotomy t 0 with h1 | rfl | h1
  · exact (h.banks .left (mem_image_of_mem _ ⟨t, by simpa [Side.ray, Side.sign] using h1, rfl⟩)).imp (fun h => mem_iUnion.2 ⟨_, h⟩) id
  · exact Or.inr (by simpa [realPt] using h.tip)
  · exact (h.banks .right (mem_image_of_mem _ ⟨t, by simpa [Side.ray, Side.sign] using h1, rfl⟩)).imp (fun h => mem_iUnion.2 ⟨_, h⟩) id

theorem flank_of (h : Cutd d F P r Z) {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hp : d.f (realPt t) ∉ P.trace) : d.f (realPt t) ∈ F s :=
  (h.banks s (mem_image_of_mem _ ⟨t, ht, rfl⟩)).resolve_right hp

theorem path_of (h : Cutd d F P r Z) {t : ℝ} (hp : d.f (realPt t) ∉ ⋃ t, F t) : d.f (realPt t) ∈ P.trace :=
  (h.val t).resolve_left hp

theorem flanks_closed (h : Cutd d F P r Z) : IsClosed (⋃ t, F t) := isClosed_iUnion_of_finite h.closed

theorem fcont (h : Cutd d F P r Z) : Continuous fun t : ℝ => d.f (realPt t) := line_cont h.good.2.1

theorem piece_sub (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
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

/-- What the change of charts does near a point of the line. -/
structure Chg (d d' : ChordData) (Z : Set Sph) (I : Set ℝ) (T : ℝ → ℝ) : Prop where
  op : IsOpen I
  cont : ContinuousOn T I
  mono : MonotoneOn T I
  eq : ∀ t ∈ I, d'.f (realPt (T t)) = d.f (realPt t)
  mem : ∀ t ∈ I, d.f (realPt t) ∈ Z

variable {I : Set ℝ} {T : ℝ → ℝ}

theorem Chg.near (c : Chg d d' Z I T) {t : ℝ} (ht : t ∈ I) {O : Set ℝ} (hO : IsOpen O) (hT : T t ∈ O) : ∀ᶠ u in 𝓝 t, u ∈ I ∧ T u ∈ O := by
  filter_upwards [c.op.mem_nhds ht, (c.cont.continuousAt (c.op.mem_nhds ht)).preimage_mem_nhds (hO.mem_nhds hT)] with u h1 h2 using ⟨h1, h2⟩

/-- At a value of only one kind the side is kept. -/
theorem pure_side (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) {s : Side} {t : ℝ} (ht : t ∈ I) (hts : t ∈ s.ray) (hp : d.f (realPt t) ∉ P.trace ∨ d.f (realPt t) ∉ ⋃ t, F t) :
    T t ∉ s.opp.ray := by
  intro hT
  rcases hp with hp | hp
  · have h1 := h.flank_of hts hp
    have h2 : d'.f (realPt (T t)) ∉ P'.trace := fun h2 => hp (N11_4Rdp.trace_match hP (c.eq t ht ▸ h2) (c.mem t ht))
    have h3 := h'.flank_of hT h2
    rw [c.eq t ht] at h3
    exact h.apart s _ (c.mem t ht) h1 ((hF s.opp _ (c.mem t ht)).2 h3)
  · have k : ∀ᶠ u in 𝓝 t, (u ∈ I ∧ T u ∈ s.opp.ray) ∧ u ∈ s.ray ∧ d.f (realPt u) ∉ ⋃ t, F t :=
      (c.near ht (ray_open _) hT).and (((ray_open s).eventually_mem hts).and (h.fcont.continuousAt.preimage_mem_nhds (h.flanks_closed.isOpen_compl.mem_nhds hp)))
    obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 k
    obtain ⟨u, hu, hne⟩ := fibre_no_interval h.good.2.1 h.good.2.2 (d.f (realPt t)) (x₀ := t + s.sign * (ρ / 2)) (half_pos hρ)
    obtain ⟨u1, u2⟩ := beside hu
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := k (by rwa [Real.dist_eq])
    obtain ⟨τ, hτ, e1⟩ := h.path_of hp
    obtain ⟨σ, hσ, e2⟩ := h.path_of k4
    rw [CurveMeas.run_rep _ hτ] at e1
    rw [CurveMeas.run_rep _ hσ] at e2
    obtain ⟨o, ho⟩ := hP
    have m1 := ho ⟨τ, hτ⟩ (Or.inl (e1 ▸ c.mem t ht))
    have m2 := ho ⟨σ, hσ⟩ (Or.inl (e2 ▸ c.mem u k1))
    have o1 := h.order s u k3 t hts (by rw [abs_ray k3, abs_ray hts]; exact u1) ⟨σ, hσ⟩ ⟨τ, hτ⟩ e2.symm e1.symm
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
    have o3 := h'.order s.opp (T t) hT (T u) k2 o2 (o ⟨τ, hτ⟩) (o ⟨σ, hσ⟩) (by rw [c.eq t ht, ← e1, m1]) (by rw [c.eq u k1, ← e2, m2])
    have o4 := le_antisymm o1 (o.le_iff_le.1 o3)
    exact hne (by rw [← e2, ← e1, o4])

theorem keep_side (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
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
  have h3 : T u ∈ s.opp.ray := opp_mem.2 (lt_of_le_of_ne (h1.trans hT) (mul_ne_zero (by cases s <;> simp [Side.sign]) h2))
  obtain ⟨η, hη, k'⟩ := Metric.eventually_nhds_iff.1 ((c.near k1 (ray_open _) h3).and ((ray_open s).eventually_mem k2))
  obtain ⟨v, hv, hp⟩ := h.thin (u - η) (u + η) (by linarith)
  obtain ⟨⟨a1, a2⟩, a3⟩ := k' (y := v) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  exact pure_side h h' hF hP c a1 a3 hp a2

theorem ray_opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem keep_zero (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) (ht : (0 : ℝ) ∈ I) : T 0 = 0 := by
  by_contra hne
  obtain ⟨s, hs⟩ : ∃ s : Side, T 0 ∈ s.ray := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h1⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h1⟩
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 (c.near ht (ray_open _) hs)
  obtain ⟨v, hv, hp⟩ := h.thin (0 + s.opp.sign * (ρ / 2) - ρ / 2) (0 + s.opp.sign * (ρ / 2) + ρ / 2) (by linarith)
  obtain ⟨u1, u2⟩ := beside hv
  obtain ⟨a1, a2⟩ := k (by rwa [Real.dist_eq])
  refine pure_side h h' hF hP c (s := s.opp) a1 (by rw [ray_mem]; simpa using u1) hp ?_
  rwa [ray_opp_opp]

theorem cum_near (w : Word) (s : Side) (ρ : ℝ) : ∃ η > 0, ∀ t, ρ ≤ t → t < ρ + η → w.cum s t = w.cum s ρ := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N10_7.eventually_cum_right w s ρ)
  refine ⟨b - ρ, sub_pos.2 hb, fun t h1 h2 => ?_⟩
  rcases h1.eq_or_lt with rfl | h1
  · rfl
  · exact h ⟨h1, by linarith⟩

theorem keep_cum (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    (c : Chg d d' Z I T) {s : Side} {t : ℝ} (ht : t ∈ I) (hts : t ∈ s.ray) : d.w.cum s |t| = d'.w.cum s |T t| := by
  obtain ⟨η, hη, k1⟩ := cum_near d.w s |t|
  obtain ⟨η', hη', k2⟩ := cum_near d'.w s |T t|
  have hTs := keep_side h h' hF hP c ht hts
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 (c.near ht (isOpen_lt (continuous_const.mul continuous_id) continuous_const) (O := {x | s.sign * x < |T t| + η'})
    (by show s.sign * T t < _; rw [abs_ray hTs]; linarith))
  have hm : 0 < min ρ η := lt_min hρ hη
  obtain ⟨v, hv, hp⟩ := h.thin (t + s.sign * (min ρ η / 2) - min ρ η / 2) (t + s.sign * (min ρ η / 2) + min ρ η / 2) (by linarith)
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
  rcases hp with hp | hp
  · rw [h.flank s v hvs hp, h'.flank s (T v) hTv]
    rw [c.eq v a1]
    exact fun h2 => hp (N11_4Rdp.trace_match hP h2 hZ)
  · rw [h.path s v hvs hp, h'.path s (T v) hTv]
    rw [c.eq v a1]
    intro h2
    obtain ⟨t, h2⟩ := mem_iUnion.1 h2
    exact hp (mem_iUnion.2 ⟨t, (hF t _ hZ).2 h2⟩)

theorem matches_left (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hZc : IsClosed Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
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
theorem agreeAt (h : Cutd d F P r Z) (h' : Cutd d' F' P' r Z) (hZc : IsClosed Z) (hF : ∀ s, ∀ p ∈ Z, p ∈ F s ↔ p ∈ F' s) (hP : OrderedMatch Z P P')
    {q : Sph} (hq : q ∈ d.region) (hq' : q ∈ d'.region) : AgreeAt d d' Z q := by
  have hF' : ∀ s, ∀ p ∈ Z, p ∈ F' s ↔ p ∈ F s := fun s p hp => (hF s p hp).symm
  have hP' := N11_4Rdp.match_symm hP
  have h1 := piece_sub h h' hF hP hq hq'
  have h2 := piece_sub h' h hF' hP' hq' hq
  exact ⟨h1.antisymm h2, fun u hu hz he => matches_left h h' hZc hF hP h1 hu hz he, fun u hu hz he => matches_left h' h hZc hF' hP' h2 hu hz he⟩

end Cutd

end IGBlueprint.Lib.N11_4Rmt
