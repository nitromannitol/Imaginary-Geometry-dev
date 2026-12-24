import IGBlueprint.Lib.N11_4SqfStp

/-! # Node 11.4, the middle of a walk, `RecStep`: the boundary of the shut domain

A point of the closure of the new domain which is in the old one is in the new one, or on the end of the gate (`Stp.bd`). The middle `g ⟨4, 1/2⟩` of the end has one
access in the new chord (`Stp.tip_uniq`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb

variable {g : ℂ → Sph} {E : Comparison 1}

/-- The half `0 < re ≤ 4` of the gate without rails, and the other one. -/
def posS : Set ℂ := {p | 0 < p.re ∧ p.re ≤ 4 ∧ p.im ∈ Ioo 0 1}
def negS : Set ℂ := {p | -4 ≤ p.re ∧ p.re < 0 ∧ p.im ∈ Ioo 0 1}

theorem posS_conn : IsPreconnected posS := by
  have e : posS = Ioc (0 : ℝ) 4 ×ℂ Ioo 0 1 := by ext z; exact (and_assoc (a := 0 < z.re)).symm
  rw [e]
  exact (((convex_Ioc _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

theorem negS_conn : IsPreconnected negS := by
  have e : negS = Ico (-4 : ℝ) 0 ×ℂ Ioo 0 1 := by ext z; exact (and_assoc (a := -4 ≤ z.re)).symm
  rw [e]
  exact (((convex_Ico _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

theorem posS_long : posS ⊆ long := fun p h => ⟨abs_le.2 ⟨by linarith [h.1], h.2.1⟩, h.2.2.1.le, h.2.2.2.le⟩
theorem negS_long : negS ⊆ long := fun p h => ⟨abs_le.2 ⟨h.1, by linarith [h.2.1]⟩, h.2.2.1.le, h.2.2.2.le⟩

namespace Stp

theorem openR (S : Stp g E) (t : Bool) : IsOpen (E.A t).d.region := (S.good t).2.1.1.2.1.1

/-- The two halves are off the middle line. -/
theorem half_off (S : Stp g E) {K : Set ℂ} (h1 : K ⊆ long) (h2 : ∀ p ∈ K, p.im ∈ Ioo 0 1) (h3 : ∀ p ∈ K, p.re ≠ 0) :
    g '' K ⊆ E.before.d.region \ g '' transverse := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨S.inside p (h1 hp) (h2 p hp), ?_⟩
  rintro ⟨t, ht, e⟩
  exact h3 p hp (S.inj (trans_sub_long ht) (h1 hp) e ▸ ht.2)

theorem neg_in (S : Stp g E) : g '' negS ⊆ frontOf E.before.d.region g := by
  have h0 : (⟨-1, 1/2⟩ : ℂ) ∈ negS := by constructor <;> norm_num
  have h1 := S.half_off negS_long (fun p hp => hp.2.2) fun p hp => hp.2.1.ne
  exact stay (negS_conn.image _ (S.cont.mono negS_long)) h1 ⟨_, h0, rfl⟩ (mem_connectedComponentIn (h1 ⟨_, h0, rfl⟩))

theorem pos_out (S : Stp g E) {p : ℂ} (hp : p ∈ posS) : g p ∉ frontOf E.before.d.region g := by
  intro h
  have h0 : (⟨1, 1/2⟩ : ℂ) ∈ posS := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have h1 := S.half_off posS_long (fun p hp => hp.2.2) fun p hp => hp.1.ne'
  have h2 := stay (posS_conn.image _ (S.cont.mono posS_long)) h1 ⟨p, hp, rfl⟩ h ⟨_, h0, rfl⟩
  have h3 := S.one ⟨1, 1/2⟩ ⟨by norm_num, by norm_num, by norm_num⟩ h2
  norm_num at h3

theorem openF (S : Stp g E) : IsOpen (frontOf E.before.d.region g) := ((S.openR false).sdiff (closed_trans S.cont)).connectedComponentIn

/-- The part before the gate is closed in the domain, up to the middle line. -/
theorem front_cl (_S : Stp g E) {p : Sph} (h : p ∈ closure (frontOf E.before.d.region g)) (hr : p ∈ E.before.d.region) :
    p ∈ frontOf E.before.d.region g ∨ p ∈ g '' transverse := by
  by_contra hn
  rw [not_or] at hn
  have hc : IsPreconnected (insert p (frontOf E.before.d.region g)) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset h subset_closure)
  have hs : insert p (frontOf E.before.d.region g) ⊆ E.before.d.region \ g '' transverse :=
    insert_subset ⟨hr, hn.2⟩ (connectedComponentIn_subset _ _)
  obtain ⟨q, hq⟩ : (frontOf E.before.d.region g).Nonempty := closure_nonempty_iff.1 ⟨p, h⟩
  exact hn.1 (stay hc hs (mem_insert_of_mem _ hq) hq (mem_insert _ _))

theorem end_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : (⟨4, y⟩ : ℂ) ∈ posS := ⟨by norm_num, le_rfl, hy⟩

theorem end_off (S : Stp g E) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : g ⟨4, y⟩ ∉ closure (frontOf E.before.d.region g) := fun h => by
  rcases S.front_cl h (S.inside _ (posS_long (end_pos hy)) hy) with k | k
  · exact S.pos_out (end_pos hy) k
  · exact (S.half_off posS_long (fun p hp => hp.2.2) (fun p hp => hp.1.ne') ⟨_, end_pos hy, rfl⟩).2 k

theorem end_out (S : Stp g E) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : g ⟨4, y⟩ ∉ E.alt.d.region := by
  rw [S.region]
  rintro (h | ⟨p, hp, e⟩)
  · exact S.pos_out (end_pos hy) h
  · rw [S.inj (rect_sub_long hp) (posS_long (end_pos hy)) e] at hp
    have := hp.1
    norm_num at this

theorem sub (S : Stp g E) : E.alt.d.region ⊆ E.before.d.region := by
  rw [S.region]
  refine union_subset ((connectedComponentIn_subset _ _).trans sdiff_subset) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact S.inside z (rect_sub_long hz) hz.2

/-- **The new part of the boundary is the end of the gate.** -/
theorem bd (S : Stp g E) {p : Sph} (h : p ∈ closure E.alt.d.region) (hr : p ∈ E.before.d.region) :
    p ∈ E.alt.d.region ∨ ∃ y ∈ Ioo (0 : ℝ) 1, p = g ⟨4, y⟩ := by
  have inn : ∀ t ∈ long, g t ∈ E.before.d.region → t.im ∈ Ioo 0 1 := fun t ht hm => by
    by_contra k
    refine S.rails t ht ?_ hm
    by_contra k'
    rw [not_or] at k'
    exact k ⟨lt_of_le_of_ne ht.2.1 (Ne.symm k'.1), lt_of_le_of_ne ht.2.2 k'.2⟩
  have sb := S.region
  rw [sb, closure_union] at h
  rcases h with h | h
  · rcases S.front_cl h hr with k | ⟨t, ht, rfl⟩
    · exact .inl (sb ▸ .inl k)
    · refine .inl (sb ▸ .inr ⟨t, ⟨?_, inn t (trans_sub_long ht) hr⟩, rfl⟩)
      rw [show t.re = 0 from ht.2]; norm_num
  · have h1 : closure (g '' rect) ⊆ g '' long := closure_minimal (image_mono rect_sub_long) S.closedL
    obtain ⟨t, ht, rfl⟩ := h1 h
    have hi := inn t ht hr
    rcases lt_or_eq_of_le ht.1 with k | k
    · exact .inl (sb ▸ .inr ⟨t, ⟨k, hi⟩, rfl⟩)
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4)).1 k with e | e
      · exact .inr ⟨t.im, hi, congrArg g (Complex.ext e rfl)⟩
      · exact .inl (sb ▸ .inl (S.neg_in ⟨t, ⟨e.ge, by rw [e]; norm_num, hi⟩, rfl⟩))

/-- The new domain is locally connected at the middle of the end. -/
theorem tip_local (S : Stp g E) : LocalAt E.alt.d.region (g ⟨4, 1/2⟩) := by
  intro s hs
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
  have hm : (⟨4, 1/2⟩ : ℂ) ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 ∨ (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := .inr ⟨by norm_num, by norm_num⟩
  have hy : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := posS_long (end_pos hy)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1 ((S.cont _ hl).preimage_mem_nhdsWithin hO)
  have hsub : rect ∩ Metric.ball (⟨4, 1/2⟩ : ℂ) r ⊆ rect := inter_subset_left
  have cv : IsPreconnected (rect ∩ Metric.ball (⟨4, 1/2⟩ : ℂ) r) := by
    have e : rect = Ioo (-4 : ℝ) 4 ×ℂ Ioo 0 1 := by ext z; exact and_congr_left fun _ => abs_lt
    rw [e]
    exact ((((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).inter (convex_ball _ _)).isPreconnected
  refine ⟨g '' (rect ∩ Metric.ball (⟨4, 1/2⟩ : ℂ) r), ?_, ?_, cv.image _ (S.cont.mono (hsub.trans rect_sub_long))⟩
  · rintro _ ⟨p, ⟨hp, hb⟩, rfl⟩
    exact hOs ⟨hrO ⟨hb, rect_sub_long hp⟩, S.region ▸ .inr ⟨p, hp, rfl⟩⟩
  · have cK : IsClosed (closure (frontOf E.before.d.region g) ∪ g '' (long \ Metric.ball (⟨4, 1/2⟩ : ℂ) r)) :=
      isClosed_closure.union (((longK.diff Metric.isOpen_ball).image_of_continuousOn (S.cont.mono sdiff_subset)).isClosed)
    have nK : g ⟨4, 1/2⟩ ∉ closure (frontOf E.before.d.region g) ∪ g '' (long \ Metric.ball (⟨4, 1/2⟩ : ℂ) r) := by
      rintro (h | ⟨p, hp, e⟩)
      · exact S.end_off hy h
      · rw [S.inj hp.1 hl e] at hp
        exact hp.2 (Metric.mem_ball_self hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (cK.isOpen_compl.mem_nhds nK), self_mem_nhdsWithin] with p h1 h2
    rw [S.region] at h2
    rcases h2 with h2 | ⟨t, ht, rfl⟩
    · exact absurd (.inl (subset_closure h2)) h1
    · refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      by_contra k
      exact h1 (.inr ⟨t, ⟨rect_sub_long ht, k⟩, rfl⟩)

/-- **The middle of the end has one access.** -/
theorem tip_uniq (S : Stp g E) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (eu : E.alt.d.f u = g ⟨4, 1/2⟩) (ev : E.alt.d.f v = g ⟨4, 1/2⟩) :
    u = v := fibre_unique_of_local (S.good true).2.1 (S.good true).2.2 S.tip_local hu hv eu ev

/-- A point of the new boundary off the gate is a point of the old boundary. -/
theorem lau_uniq (S : Stp g E) (hl : E.alt.d.launch = E.before.d.launch) (h : ∀ v : ℝ, E.before.d.f (realPt v) = E.before.d.launch → v = 0) :
    ∀ v : ℝ, E.alt.d.f (realPt v) = E.alt.d.launch → v = 0 := by
  intro v hv
  by_contra h0
  have hn : E.alt.d.f (realPt v) ∉ g '' long := by rw [hv, hl]; exact S.lau
  obtain ⟨x, hx⟩ := S.dn.ex v h0 hn
  obtain ⟨h1, -, h2, -⟩ := S.dn.pair x v hx
  exact h1 (h x (h2.trans (hv.trans hl)))

end Stp
end IGBlueprint.Lib.N11_4Sqf
