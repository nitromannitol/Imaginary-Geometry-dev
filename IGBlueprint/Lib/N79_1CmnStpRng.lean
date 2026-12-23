import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N79_1RingUnique

/-!
# Node 79.1, `StopStep`: rings of one modulus and nested holes

`nested_image`: two normalized maps of one ring into the disk off nested sets `K ⊆ K'` have the same image, so `K'` adds nothing in the
image of the first one (strict monotonicity of the modulus of a ring).
-/

set_option autoImplicit false

open Set Filter Topology Metric Complex
open IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.RingGrowth

namespace IGBlueprint.Lib.N79_1CmnStp

variable {K K' : Set ℂ} {k k' : ℂ → ℂ} {ρ ρ' s : ℝ}

/-- Points of the ring which are not near the outer circle are not sent near the outer circle. -/
theorem good_back (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) {r : ℝ} (h : RingGood K r k) :
    ∀ c < 1, ∃ b < 1, ∀ z ∈ ann r, b < ‖k z‖ → c < ‖z‖ := by
  intro c hc
  obtain ⟨δ, hδ, hin⟩ := h.inner ((1 - ρ) / 2) (by linarith)
  set C : Set ℂ := {z | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ c} with hC
  have hCc : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) c).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    exact mem_closedBall_zero_iff.2 hz.2
  have hCa : C ⊆ ann r := fun z hz => ⟨by have := hz.1; linarith, hz.2.trans_lt hc⟩
  obtain ⟨m, hm1, hm⟩ : ∃ m < (1 : ℝ), ∀ z ∈ C, ‖k z‖ ≤ m := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨y, hy, hmax⟩ := hCc.exists_isMaxOn hne ((h.holo.continuousOn.mono hCa).norm)
      exact ⟨‖k y‖, mem_ball_zero_iff.1 (h.maps (hCa hy)).1, fun z hz => hmax hz⟩
  refine ⟨max m ((1 + ρ) / 2), max_lt hm1 (by linarith), fun z hz hb => ?_⟩
  by_contra hcz
  rcases lt_or_ge ‖z‖ (r + δ) with h1 | h1
  · obtain ⟨p, hp, hpd⟩ := hin z hz h1
    have h2 := norm_le_norm_add_norm_sub' (k z) p
    have h3 := hKρ p hp
    have h4 := (le_max_right m ((1 + ρ) / 2)).trans_lt hb
    linarith
  · exact absurd ((le_max_left m ((1 + ρ) / 2)).trans_lt hb) (not_lt.2 (hm z ⟨h1, not_lt.1 hcz⟩))

/-- A normalized map is a ring map onto the disk off the complement of its image. -/
theorem good_map (hs : 0 < s) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (h : RingGood K (Real.exp (-s)) k) :
    RingMap (ball 0 1 \ k '' ann (Real.exp (-s))) s k := by
  have hsub : k '' ann (Real.exp (-s)) ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (h.maps hz).1
  refine ⟨hs, h.holo, ?_, fun ε hε => ?_, good_back hρ hKρ h⟩
  · rw [sdiff_sdiff_cancel_left hsub]
    exact h.inj.bijOn_image
  · obtain ⟨δ, hδ, hd⟩ := h.outer ε hε
    exact ⟨1 - δ, by linarith, fun z hz hz1 => hd z hz hz1⟩

/-- The image off a larger set lies in the image off the smaller one. -/
theorem image_le (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hK' : IsClosed K') (hKρ' : ∀ p ∈ K', ‖p‖ ≤ ρ)
    (hKK : K ⊆ K') {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (h : RingGood K r k) (h' : RingGood K' r k') : k' '' ann r ⊆ k '' ann r := by
  have s1 := image_spec hK hρ hρ0 hKρ hr h
  have s2 := image_spec hK' hρ hρ0 hKρ' hr h'
  have hV : IsOpen (k '' ann r) := isOpen_image_of_injOn (isOpen_ann r) h.holo h.inj (isOpen_ann r) Subset.rfl
  have hV' : IsPreconnected (k' '' ann r) := (isPreconnected_ring hr0).image k' h'.holo.continuousOn
  have hm : (((ρ + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
    have : ‖(((ρ + 1) / 2 : ℝ) : ℂ)‖ = (ρ + 1) / 2 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  refine hV'.subset_of_closure_inter_subset hV ⟨_, s2.2 hm, s1.2 hm⟩ ?_
  rintro ζ ⟨hζ, z, hz, rfl⟩
  have h1 := h'.maps hz
  exact s1.1 ⟨hζ, h1.1, fun h2 => h1.2 (hKK h2)⟩

/-- **Nested holes with rings of one modulus.** The larger set does not meet the image of the first ring. -/
theorem nested_image (hs : 0 < s) (hK : IsClosed K) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hK' : IsClosed K') (hρ' : ρ' < 1)
    (hKρ' : ∀ p ∈ K', ‖p‖ ≤ ρ') (hKK : K ⊆ K') (h : RingGood K (Real.exp (-s)) k) (h' : RingGood K' (Real.exp (-s)) k') :
    Disjoint (k '' ann (Real.exp (-s))) K' := by
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hle := image_le (ρ := max (max ρ ρ') 0) hK (max_lt (max_lt hρ hρ') one_pos) (le_max_right _ _)
    (fun p hp => (hKρ p hp).trans ((le_max_left _ _).trans (le_max_left _ _))) hK'
    (fun p hp => (hKρ' p hp).trans ((le_max_right _ _).trans (le_max_left _ _))) hKK (Real.exp_pos _).le hr1 h h'
  have h1 := good_map hs hρ hKρ h
  have h2 := good_map hs hρ' hKρ' h'
  have h3 : ball 0 1 \ k' '' ann (Real.exp (-s)) ⊆ ball 0 1 \ k '' ann (Real.exp (-s)) := by
    by_contra hne
    exact lt_irrefl _ (N79_1RingEdge.smaller_modulus h1 h2 (sdiff_subset_sdiff_right hle) hne sdiff_subset)
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzK
  have hb := (h.maps hz).1
  have h4 : k z ∈ k' '' ann (Real.exp (-s)) := by
    by_contra hn
    exact (h3 ⟨hb, hn⟩).2 ⟨z, hz, rfl⟩
  obtain ⟨w, hw, e⟩ := h4
  exact (h'.maps hw).2 (e ▸ hzK)

end IGBlueprint.Lib.N79_1CmnStp
