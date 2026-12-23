import IGBlueprint.Lib.N43_2FinBar
import IGBlueprint.Lib.N43_2FinCut
import IGBlueprint.Lib.N15_3Access

/-!
# Node 43.2: two arcs separate the end of a path

`faces`: the two sides of a crosscut of the half-plane. `contact`: a contact with one of the arcs. `barrierStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc mem_jordanIn_or_mem_jordanOut)
open InteractingSLE.WangWu (jordanIn jordanOut disjoint_jordanIn_jordanOut isOpen_jordanOut isCompact_of_isJordanCurve')

theorem faces {c : ℝ → ℂ} {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hc : IsArcFrom c x₁ x₂) (hH : ∀ w ∈ arc c, w = x₁ ∨ w = x₂ ∨ w ∈ H) :
    ∃ D₁ D₂ : Set ℂ, IsOpen D₁ ∧ IsOpen D₂ ∧ Disjoint D₁ D₂ ∧ (∀ w ∈ H, w ∈ D₁ ∪ D₂ ∪ arc c) ∧
      (∀ m ∈ Ioo x₁ x₂, (m : ℂ) ∈ D₁) ∧ (∀ m : ℝ, m < x₁ ∨ x₂ < m → (m : ℂ) ∈ D₂) ∧ ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → w ∈ D₂ := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  let γ : ℝ → ℂ := fun t => c t - x₁
  have hγ : N5_4Fin.Arc γ (x₂ - x₁) := by
    refine ⟨c1.sub continuousOn_const, fun p hp q hq h => c2 hp hq (sub_left_injective h), by simp [γ, c3],
      by simp [γ, c4], by linarith, fun t ht => ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have h1 : c t ∈ H := by
      rcases hH _ ⟨t, ht', rfl⟩ with h | h | h
      · exact absurd (c2 ht' ⟨le_rfl, zero_le_one⟩ (h.trans c3.symm)) ht.1.ne'
      · exact absurd (c2 ht' ⟨zero_le_one, le_rfl⟩ (h.trans c4.symm)) ht.2.ne
      · exact h
    have h2 : 0 < (c t).im := h1
    show 0 < (c t - x₁).im
    simpa using h2
  have hs : Continuous fun w : ℂ => w - x₁ := by fun_prop
  have hreal : ∀ m : ℝ, (m : ℂ) - x₁ = ((m - x₁ : ℝ) : ℂ) := fun m => by push_cast; rfl
  refine ⟨_, _, hγ.isOpen_pocket.preimage hs, (isOpen_jordanOut hγ.isJordan).preimage hs,
    (disjoint_jordanIn_jordanOut _).preimage _, fun w hw => ?_, fun m hm => ?_, fun m hm => ?_, ?_⟩
  · by_cases h : w - x₁ ∈ N5_4Fin.dbl γ
    · right
      have h1 : 0 < (w - x₁).im := by have : 0 < w.im := hw; simpa using this
      obtain ⟨t, ht, h2⟩ := (hγ.mem_dbl_of_im_pos h1).1 h
      exact ⟨t, ht, sub_left_injective h2⟩
    · left; exact mem_jordanIn_or_mem_jordanOut h
  · rw [mem_preimage, hreal]; exact hγ.real_mem_pocket.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · rw [mem_preimage, hreal]
    exact hγ.real_mem_out (hm.imp (fun h => by linarith) fun h => by linarith)
  · obtain ⟨R, hR⟩ := (hγ.isBounded_pocket.union (isCompact_of_isJordanCurve' hγ.isJordan).isBounded).subset_closedBall 0
    refine ⟨R + ‖(x₁ : ℂ)‖, fun w hw => ?_⟩
    have h1 : w - x₁ ∉ N5_4Fin.pocket γ ∪ N5_4Fin.dbl γ := fun h => by
      have h2 := hR h
      rw [mem_closedBall, dist_zero_right] at h2
      linarith [norm_sub_norm_le w (x₁ : ℂ)]
    exact (mem_jordanIn_or_mem_jordanOut fun h => h1 (Or.inr h)).resolve_left fun h => h1 (Or.inl h)

/-- **A contact with one of the arcs.** -/
theorem contact {β x : ℝ → ℂ} {x₀ s₁ t : ℝ} {I : Set ℝ} {K B D₁ D₂ T : Set ℂ} (hβ : Foot β x₀) (hs₁ : s₁ ∈ Ioc (0 : ℝ) 1)
    (hK : IsCompact K) (hB : IsCompact B) (hd : Disjoint (β '' Icc 0 s₁) B) (hT : T = β '' Icc 0 s₁ ∪ K ∪ B)
    (hsK : β s₁ ∈ K) (hst : Stays β x I) (ht : t ∈ I) (hxT : x t ∈ β '' Icc 0 s₁) (hxK : ∀ t' ∈ I, t ≤ t' → x t' ∉ K)
    (hxH : MapsTo x I H) (hloc : LocArc x t) (h1 : IsOpen D₁) (h2 : IsOpen D₂) (hD : Disjoint D₁ D₂)
    (hcov : ∀ w ∈ H, w ∈ D₁ ∪ D₂ ∪ T) :
    ((∀ᶠ u in 𝓝 t, x u ∈ D₁ ∪ T) ∨ ∀ᶠ u in 𝓝 t, x u ∈ D₂ ∪ T) ∧ ¬ ∀ᶠ u in 𝓝 t, x u ∈ T := by
  obtain ⟨s, hs, he⟩ := hxT
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    have h3 : 0 < (x t).im := hxH ht
    rw [← he, ← h, hβ.start] at h3
    simp at h3
  have hss : s < s₁ := lt_of_le_of_ne hs.2 fun h => hxK t ht le_rfl (by rw [← he, h]; exact hsK)
  have hs1 : s < 1 := hss.trans_le hs₁.2
  have hbl : Blocks β x s t := by
    refine (hst s ⟨hs0, hs1⟩ t ht he).resolve_right fun h => ?_
    obtain ⟨t', ht', h3, h4⟩ := h s₁ ⟨hss.le, hs₁.2⟩
    exact hxK t' ht' h3 (h4 ▸ hsK)
  obtain ⟨b1, b2, e, f, b3, b4⟩ := hbl
  have hsub : Icc 0 s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs₁.2
  have hTc : ∀ N ∈ 𝓝 s, ∃ O ∈ 𝓝 (β s), ∀ w ∈ O, w ∈ T → w ∈ β '' N := by
    intro N hN
    have hC : IsClosed (β '' (Icc 0 s₁ \ interior N) ∪ K ∪ B) :=
      ((((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
        (hβ.cont.mono (sdiff_subset.trans hsub))).union hK).union hB).isClosed
    refine ⟨_, hC.isOpen_compl.mem_nhds ?_, fun w hw hwT => ?_⟩
    · rintro ((⟨r, hr, h3⟩ | h3) | h3)
      · have := hβ.inj (hsub hr.1) (hsub hs) h3
        exact hr.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
      · exact hxK t ht le_rfl (he ▸ h3)
      · exact disjoint_left.1 hd ⟨s, hs, rfl⟩ h3
    · rw [hT] at hwT
      rcases hwT with (⟨r, hr, rfl⟩ | h3) | h3
      · by_contra h4
        exact hw (Or.inl (Or.inl ⟨r, ⟨hr, fun h5 => h4 ⟨r, interior_subset h5, rfl⟩⟩, rfl⟩))
      · exact absurd (Or.inl (Or.inr h3)) hw
      · exact absurd (Or.inr h3) hw
  have hxc := hloc.contAt
  have hco : ∀ᶠ r in 𝓝 s, ContinuousAt β r := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with r hr using hβ.cont.continuousAt (Icc_mem_nhds hr.1 hr.2)
  constructor
  · refine side_near b3 hco hTc ?_ h1 h2 hD ?_ he hxc b4
    · filter_upwards [Ioo_mem_nhds hs0 hss] with r hr
      rw [hT]; exact Or.inl (Or.inl ⟨r, Ioo_subset_Icc_self hr, rfl⟩)
    · filter_upwards [QuantumZipper.isOpen_H.mem_nhds (hβ.up s ⟨hs0, hs1.le⟩)] with w hw using hcov w hw
  · intro h
    refine no_run hβ.cont hβ.inj hloc (hsub hs) he b1 b2 ?_
    obtain ⟨O, hO, hOT⟩ := hTc _ (Icc_mem_nhds hs0 hs1)
    filter_upwards [h, hxc.eventually_mem (he ▸ hO)] with u hu hu' using hOT _ hu' hu

theorem barrierStep : BarrierStep := by
  intro x I hIo hI _ hxc hxH hloc hesc β₁ β₂ x₁ x₂ hx F₁ F₂ S₁ S₂ m hm q hq hqx hcm hcq
  obtain ⟨c, s₁, s₂, K, hs₁, hs₂, hK, hKH, k1, k2, hc, hcT, hdis⟩ := exists_cut F₁ F₂ hx.ne
  have hup : ∀ {β : ℝ → ℂ} {x₀ s' : ℝ}, Foot β x₀ → s' ≤ 1 → ∀ w ∈ β '' Icc 0 s', w = x₀ ∨ w ∈ H := by
    rintro β x₀ s' hβ hs' _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · left; rw [← h, hβ.start]
    · right; exact hβ.up r ⟨h, hr.2.trans hs'⟩
  obtain ⟨D₁, D₂, h1, h2, hD, hcov, d1, d2, R, d3⟩ := faces hx hc fun w hw => by
    rw [hcT] at hw
    rcases hw with (h | h) | h
    · exact (hup F₁ hs₁.2 w h).imp id Or.inr
    · exact Or.inr (Or.inr (hKH h))
    · exact Or.inr (hup F₂ hs₂.2 w h)
  obtain ⟨a, ha, hax⟩ := hesc K hKH hK
  have hopen : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  -- a time on each side
  obtain ⟨t₁, m1, a1, y1, hy1, e1⟩ := hcm a ha (pt '' D₁) ((hopen.isOpenMap _ h1).mem_nhds ⟨_, d1 m hm, rfl⟩)
  have hq2 : ∃ O ∈ 𝓝 q, ∀ w, pt w ∈ O → w ∈ D₂ := by
    rcases N17_2Far.frontier_half_cases hq with rfl | ⟨r, rfl⟩
    · refine ⟨_, N15_3Acc.nhds_pole_of R, fun w hw => ?_⟩
      rcases hw with h | ⟨w', hw', h⟩
      · exact absurd h (OnePoint.coe_ne_infty w)
      · rw [← OnePoint.coe_injective h]
        exact d3 w' (by simpa using hw')
    · have hr : r < x₁ ∨ x₂ < r := by
        by_contra! h
        exact hqx ⟨r, h, rfl⟩
      refine ⟨pt '' D₂, (hopen.isOpenMap _ h2).mem_nhds ⟨_, d2 r hr, rfl⟩, ?_⟩
      rintro w ⟨w', hw', h⟩
      rwa [← OnePoint.coe_injective h]
  obtain ⟨O, hO, hOD⟩ := hq2
  obtain ⟨t₂, m2, a2, e2⟩ := hcq a ha O hO
  have hJo : IsOpen (I ∩ Ioi a) := hI.inter isOpen_Ioi
  have hJ : IsPreconnected (I ∩ Ioi a) := (hIo.inter ordConnected_Ioi).isPreconnected
  have hxK : ∀ t ∈ I ∩ Ioi a, ∀ t' ∈ I, t ≤ t' → x t' ∉ K := fun t ht t' ht' h =>
    hax t' ht' (lt_of_lt_of_le ht.2 h)
  have c1 : IsCompact (β₁ '' Icc 0 s₁) :=
    isCompact_Icc.image_of_continuousOn (F₁.cont.mono (Icc_subset_Icc le_rfl hs₁.2))
  have c2 : IsCompact (β₂ '' Icc 0 s₂) :=
    isCompact_Icc.image_of_continuousOn (F₂.cont.mono (Icc_subset_Icc le_rfl hs₂.2))
  have hTcl : IsClosed (arc c) := hcT ▸ ((c1.union hK).union c2).isClosed
  have key : ∀ t ∈ I ∩ Ioi a, x t ∈ arc c →
      ((∀ᶠ u in 𝓝 t, x u ∈ D₁ ∪ arc c) ∨ ∀ᶠ u in 𝓝 t, x u ∈ D₂ ∪ arc c) ∧ ¬ ∀ᶠ u in 𝓝 t, x u ∈ arc c := by
    intro t ht hxt
    rw [hcT] at hxt
    rcases hxt with (h | h) | h
    · exact contact F₁ hs₁ hK c2 hdis hcT k1 S₁ ht.1 h (hxK t ht) hxH (hloc t ht.1) h1 h2 hD hcov
    · exact absurd h (hxK t ht t ht.1 le_rfl)
    · exact contact F₂ hs₂ hK c1 hdis.symm (hcT.trans (by ac_rfl)) k2 S₂ ht.1 h (hxK t ht) hxH (hloc t ht.1) h1 h2 hD hcov
  refine one_side hJ hJo h1 h2 hD (hxc.mono inter_subset_left) (fun t ht => hcov _ (hxH ht.1))
    (fun t ht h => (key t ht h).1) (fun t ht h => ?_) ⟨m1, a1⟩ ⟨m2, a2⟩ (OnePoint.coe_injective e1 ▸ hy1) (hOD _ e2)
  exact (key t ht h.self_of_nhds).2 h

end IGBlueprint.Lib.N43_2Fin
