import IGBlueprint.Lib.N28_2P5Site

/-!
# Node 28.2, the landing chart: a passage after its last loop

The facts on `PastLoop` used at the landing: the passage after the loop is outside of the loop or touches it at an
inner time (`Past.out_or`), the past is the past up to an earlier time and an arc (`earlier_sub`), and the last
contact and the first contact around a contact-free time (`exists_gap`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

variable {a : Passage} {u t S : ℝ}

theorem mem_earlier {v τ : ℝ} (hv : v ∈ a.I) (h : v ≤ τ) : a.pos v ∈ a.earlier τ :=
  subset_closure ⟨v, ⟨hv, h⟩, rfl⟩

theorem earlier_sub (hI : IsPath a) {σ τ : ℝ} (h : Icc σ τ ⊆ a.I) :
    a.earlier τ ⊆ a.earlier σ ∪ a.pos '' Icc σ τ := by
  have hc : IsClosed (a.pos '' Icc σ τ) := (isCompact_Icc.image_of_continuousOn (hI.cont.mono h)).isClosed
  refine closure_minimal ?_ (isClosed_closure.union hc)
  rintro _ ⟨v, ⟨hv, hvτ⟩, rfl⟩
  rcases le_total v σ with h1 | h1
  · exact Or.inl (mem_earlier hv h1)
  · exact Or.inr ⟨v, ⟨h1, hvτ⟩, rfl⟩

theorem earlier_conn (hI : IsPath a) (τ : ℝ) : IsPreconnected (a.earlier τ) :=
  ((hI.ord.inter ordConnected_Iic).isPreconnected.image _ (hI.cont.mono inter_subset_left)).closure

/-- The data of a passage after its last loop, in the terms of Jordan curves. -/
structure Past (a : Passage) (u t S : ℝ) : Prop where
  path : IsPath a
  ut : u < t
  tS : t < S
  sub : Icc u S ⊆ a.I
  cont : ContinuousOn a.pos (Icc u S)
  inj : InjOn a.pos (Ico u t)
  base : a.pos u = a.pos t
  inj' : InjOn a.pos (Icc t S)
  past : Disjoint (a.earlier t) (jordanOut (a.pos '' Icc u t))
  out_or : ∀ v ∈ Ioc t S, a.pos v ∈ jordanOut (a.pos '' Icc u t) ∨ ∃ y ∈ Ioo u t, a.pos v = a.pos y
  order : ∀ r ∈ Ioc t S, ∀ r' ∈ Ioc t S, ∀ y ∈ Icc u t, ∀ y' ∈ Icc u t, a.pos r = a.pos y →
    a.pos r' = a.pos y' → u < y ∧ y < t ∧ (r < r' → y < y')
  off : ∀ r r', t ≤ r → r < r' → r' ≤ S → ∃ v ∈ Ioo r r', a.pos v ∉ a.pos '' Icc u t

theorem Past.jordan (h : Past a u t S) : IsJordanCurve (a.pos '' Icc u t) :=
  loop_jordan h.ut (h.cont.mono (Icc_subset_Icc_right h.tS.le)) h.inj h.base

theorem past_of (hI : IsPath a) (h : PastLoop a u t S) : Past a u t S := by
  have hl := h.loop
  have hsub : Icc u S ⊆ a.I := hI.ord.out (hl.sub ⟨le_rfl, hl.lt.le⟩) h.mem
  have hc := hI.cont.mono hsub
  have hJ : IsJordanCurve (a.pos '' Icc u t) :=
    loop_jordan hl.lt (hc.mono (Icc_subset_Icc_right h.lt.le)) hl.inj hl.base
  refine ⟨hI, hl.lt, h.lt, hsub, hc, hl.inj, hl.base, h.inj, outer_eq _ ▸ hl.past, fun v hv => ?_, h.order, h.off⟩
  have h1 := hl.future v (hsub ⟨hl.lt.le.trans hv.1.le, hv.2⟩) hv.1
  rw [outer_eq, closure_jordanOut hJ] at h1
  rcases h1 with h1 | ⟨y, hy, h1⟩
  · exact Or.inl h1
  · obtain ⟨h2, h3, -⟩ := h.order v hv v hv y hy y hy h1.symm h1.symm
    exact Or.inr ⟨y, ⟨h2, h3⟩, h1.symm⟩

namespace Past

variable (h : Past a u t S)
include h

theorem contL : ContinuousOn a.pos (Icc u t) := h.cont.mono (Icc_subset_Icc_right h.tS.le)

/-- The past at a time after the loop meets the outside only in the simple arc. -/
theorem earlier_out {τ : ℝ} (hτ : τ ∈ Icc t S) {z : ℂ} (hz : z ∈ a.earlier τ)
    (hz' : z ∈ jordanOut (a.pos '' Icc u t)) : z ∈ a.pos '' Icc t τ := by
  rcases earlier_sub h.path (fun v hv => h.sub ⟨h.ut.le.trans hv.1, hv.2.trans hτ.2⟩ : Icc t τ ⊆ a.I) hz with h1 | h1
  · exact absurd hz' (disjoint_left.1 h.past h1)
  · exact h1

theorem not_earlier {τ v : ℝ} (hτ : τ ∈ Icc t S) (hv : v ∈ Ioc τ S)
    (hv' : a.pos v ∈ jordanOut (a.pos '' Icc u t)) : a.pos v ∉ a.earlier τ := fun h1 => by
  obtain ⟨w, hw, h2⟩ := h.earlier_out hτ h1 hv'
  have := h.inj' ⟨hw.1, hw.2.trans hτ.2⟩ ⟨hτ.1.trans hv.1.le, hv.2⟩ h2
  linarith [hw.2, hv.1]

theorem out_of_off {v : ℝ} (hv : v ∈ Ioc t S) (h1 : a.pos v ∉ a.pos '' Icc u t) :
    a.pos v ∈ jordanOut (a.pos '' Icc u t) := by
  rcases h.out_or v hv with h2 | ⟨y, hy, h2⟩
  · exact h2
  · exact absurd ⟨y, Ioo_subset_Icc_self hy, h2.symm⟩ h1

/-- **The gap before a landing.** -/
theorem exists_gap {s m : ℝ} (hs : s ∈ Ioc t S) (hsL : a.pos s ∈ a.pos '' Icc u t) (hm : t ≤ m) (hms : m < s) :
    ∃ g w τ yg yτ : ℝ, t ≤ g ∧ g < w ∧ m < w ∧ w < τ ∧ τ ≤ s ∧ u ≤ yg ∧ yg < yτ ∧ yτ < t ∧ a.pos g = a.pos yg ∧
      a.pos τ = a.pos yτ ∧ (∀ v ∈ Ioo g τ, a.pos v ∉ a.pos '' Icc u t) ∧ (t < g → g ∈ Ioc t S) := by
  obtain ⟨w, hw, hwL⟩ := h.off m s hm hms hs.2
  have hLc : IsClosed (a.pos '' Icc u t) := (isCompact_Icc.image_of_continuousOn h.contL).isClosed
  have hwS : w ≤ S := hw.2.le.trans hs.2
  have htw : t < w := hm.trans_lt hw.1
  have c1 : IsCompact (Icc t w ∩ a.pos ⁻¹' (a.pos '' Icc u t)) :=
    isCompact_Icc.of_isClosed_subset ((h.cont.mono (Icc_subset_Icc h.ut.le hwS)).preimage_isClosed_of_isClosed
      isClosed_Icc hLc) inter_subset_left
  have c2 : IsCompact (Icc w s ∩ a.pos ⁻¹' (a.pos '' Icc u t)) :=
    isCompact_Icc.of_isClosed_subset ((h.cont.mono (Icc_subset_Icc (h.ut.le.trans htw.le) hs.2)).preimage_isClosed_of_isClosed
      isClosed_Icc hLc) inter_subset_left
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := c1.exists_isGreatest ⟨t, ⟨le_rfl, htw.le⟩, ⟨t, ⟨h.ut.le, le_rfl⟩, rfl⟩⟩
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := c2.exists_isLeast ⟨s, ⟨hw.2.le, le_rfl⟩, hsL⟩
  have hgw : g < w := lt_of_le_of_ne hg1.2 fun h1 => hwL (h1 ▸ hg2)
  have hwτ : w < τ := lt_of_le_of_ne hτ1.1 fun h1 => hwL (h1 ▸ hτ2)
  have hτI : τ ∈ Ioc t S := ⟨htw.trans hwτ, hτ1.2.trans hs.2⟩
  obtain ⟨yτ, hyτ, h1⟩ := hτ2
  have h2 := h.order τ hτI τ hτI yτ hyτ yτ hyτ h1.symm h1.symm
  have hfree : ∀ v ∈ Ioo g τ, a.pos v ∉ a.pos '' Icc u t := fun v hv hvL => by
    rcases le_total v w with h3 | h3
    · exact absurd (hg3 ⟨⟨hg1.1.trans hv.1.le, h3⟩, hvL⟩) (not_le.2 hv.1)
    · exact absurd (hτ3 ⟨⟨h3, hv.2.le.trans hτ1.2⟩, hvL⟩) (not_le.2 hv.2)
  rcases hg1.1.eq_or_lt with h3 | h3
  · exact ⟨g, w, τ, u, yτ, hg1.1, hgw, hw.1, hwτ, hτ1.2, le_rfl, h2.1, h2.2.1, by rw [← h3, h.base], h1.symm, hfree,
      fun h4 => absurd h3 h4.ne⟩
  · obtain ⟨yg, hyg, h4⟩ := hg2
    have hgI : g ∈ Ioc t S := ⟨h3, hg1.2.trans hwS⟩
    have h5 := h.order g hgI τ hτI yg hyg yτ hyτ h4.symm h1.symm
    exact ⟨g, w, τ, yg, yτ, hg1.1, hgw, hw.1, hwτ, hτ1.2, hyg.1, h5.2.2 (hgw.trans hwτ), h2.2.1, h4.symm, h1.symm,
      hfree, fun _ => hgI⟩

/-- After every time there are times off the loop and off the past. -/
theorem enters {τ : ℝ} (hτ : τ ∈ Ico t S) {Γ : Set ℂ} (hΓ : Γ ⊆ a.pos '' Icc u t ∪ a.pos '' Icc t τ) :
    ∃ᶠ v in 𝓝[>] τ, a.pos v ∉ Γ := by
  intro h1
  obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show τ < S from hτ.2)).1 h1
  obtain ⟨v, hv, h3⟩ := h.off τ (min b S) hτ.1 (lt_min hb hτ.2) (min_le_right _ _)
  have hvS : v ≤ S := hv.2.le.trans (min_le_right _ _)
  refine h2 ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩ fun h4 => ?_
  rcases hΓ h4 with h5 | ⟨w, hw, h5⟩
  · exact h3 h5
  · have := h.inj' ⟨hw.1, hw.2.trans hτ.2.le⟩ ⟨hτ.1.trans hv.1.le, hvS⟩ h5
    linarith [hw.2, hv.1]

end Past

/-- A small region at a point off a compact set. -/
theorem exists_small {x : ℂ} {B K : Set ℂ} (hB : B ∈ 𝓝 x) (hK : IsCompact K) (hx : x ∉ K) :
    ∃ D ∈ regions, x ∈ D ∧ D ⊆ B ∧ IsBounded D ∧ Disjoint D K ∧ IsOpen D ∧ IsPreconnected Dᶜ := by
  have h1 : IsPreconnected ({x}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) x).isPreconnected
  obtain ⟨D, hD, h2, h3⟩ := N27_5Fin.exists_region (K := {x}) (U := interior B ∩ (ball x 1 ∩ Kᶜ)) isCompact_singleton h1
    (isOpen_interior.inter (isOpen_ball.inter hK.isClosed.isOpen_compl))
    (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hB, mem_ball_self one_pos, hx⟩)
    (isBounded_ball.subset fun z hz => hz.2.1)
  exact ⟨D, hD, h2 rfl, fun z hz => interior_subset (h3 hz).1, isBounded_ball.subset fun z hz => (h3 hz).2.1,
    disjoint_left.2 fun z hz => (h3 hz).2.2, N27_5Fin.regions_open hD, N27_5Fin.regions_compl hD⟩

/-- A path stays near a point for a short time. -/
theorem exists_near {p : ℝ → ℂ} {V : Set ℂ} (hV : IsOpen V) {v l r : ℝ} (hc : ContinuousOn p (Icc l r)) (hv : v ∈ Icc l r)
    (hpv : p v ∈ V) {δ : ℝ} (hδ : 0 < δ) : ∃ ε ∈ Ioo 0 δ, ∀ w ∈ Icc l r, |w - v| ≤ ε → p w ∈ V := by
  have h1 := hc v hv (hV.mem_nhds hpv)
  rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h1
  obtain ⟨N, hN, h2⟩ := h1
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hN
  have hm : 0 < min ε δ := lt_min hε hδ
  refine ⟨min ε δ / 2, ⟨by linarith, by linarith [min_le_right ε δ]⟩, fun w hw hwv => h2 ⟨h3 ?_, hw⟩⟩
  rw [mem_ball, Real.dist_eq]
  linarith [min_le_left ε δ]

end IGBlueprint.Lib.N28_2P5
