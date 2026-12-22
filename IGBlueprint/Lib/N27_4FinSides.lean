import IGBlueprint.Lib.N27_4FinOrder

/-!
# Node 27.4: sides of a full proper curve from sides of its completed prefixes

If a path stays on one closed side of a completion of every prefix of a proper curve, it stays on
that side of the whole curve (`full_right`, `full_left`): at a last time on the curve, the local
sides are those of a long prefix.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.Supp9B

variable {γ β : ℝ≥0 → ℂ}

/-- The last time off an open set. -/
theorem last_off {U : Set ℂ} (hU : IsOpen U) {t₁ : ℝ≥0} (hβ : ContinuousOn β (Icc 0 t₁))
    (h0 : β 0 ∉ U) (h1 : β t₁ ∈ U) :
    ∃ t < t₁, β t ∉ U ∧ β t ∈ closure U ∧ ∃ᶠ s in 𝓝[>] t, β s ∈ U ∧ s ≤ t₁ := by
  have hc : IsCompact (Icc 0 t₁ ∩ β ⁻¹' Uᶜ) :=
    isCompact_Icc.of_isClosed_subset (hβ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl)
      inter_subset_left
  obtain ⟨t, ht, hmax⟩ := hc.exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, h0⟩
  have hlt : t < t₁ := lt_of_le_of_ne ht.1.2 fun h => ht.2 (h ▸ h1)
  have hev : ∀ᶠ s in 𝓝[>] t, β s ∈ U ∧ s ≤ t₁ := by
    filter_upwards [Ioc_mem_nhdsGT hlt] with s hs
    refine ⟨?_, hs.2⟩
    by_contra h
    exact absurd (hmax ⟨⟨zero_le, hs.2⟩, h⟩) (not_le.2 hs.1)
  refine ⟨t, hlt, ht.2, ?_, hev.frequently⟩
  have h2 : Tendsto β (𝓝[>] t) (𝓝 (β t)) := by
    have := (hβ t ht.1).mono_left (nhdsWithin_mono t (show Ioc t t₁ ⊆ Icc 0 t₁ from
      fun s hs => ⟨zero_le, hs.2⟩))
    rwa [nhdsWithin_Ioc_eq_nhdsGT hlt] at this
  exact mem_closure_of_tendsto h2 (hev.mono fun _ h => h.1)

theorem tendsto_right {t₁ t : ℝ≥0} (hβ : ContinuousOn β (Icc 0 t₁)) (ht : t < t₁) :
    Tendsto β (𝓝[>] t) (𝓝 (β t)) := by
  have := (hβ t ⟨zero_le, ht.le⟩).mono_left (nhdsWithin_mono t (show Ioc t t₁ ⊆ Icc 0 t₁ from
    fun s hs => ⟨zero_le, hs.2⟩))
  rwa [nhdsWithin_Ioc_eq_nhdsGT ht] at this

theorem mem_range_of_ray (h0 : (γ 0).im = 0) {z : ℂ} (hz : z ∈ seedRayClosure γ) (him : 0 ≤ z.im) :
    ∃ r, γ r = z := by
  rcases hz with ⟨r, hr⟩ | ⟨h1, h2⟩
  · exact ⟨r, hr⟩
  · rw [h0] at h2
    exact ⟨0, Complex.ext h1.symm (by rw [h0]; linarith)⟩

theorem cover_sides (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) (z : ℂ) :
    z ∈ leftSide γ ∨ z ∈ rightSide γ ∨ z ∈ seedRayClosure γ := by
  by_cases hz : z ∈ seedRayClosure γ
  · exact Or.inr (Or.inr hz)
  · have : z ∈ leftSide γ ∪ rightSide γ := by rw [← compl_seedRayClosure_eq hγ h0]; exact hz
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem left_off (γ : ℝ≥0 → ℂ) {z : ℂ} (hz : z ∈ leftSide γ) : z ∉ seedRayClosure γ :=
  connectedComponentIn_subset _ _ hz

theorem right_off (γ : ℝ≥0 → ℂ) {z : ℂ} (hz : z ∈ rightSide γ) : z ∉ seedRayClosure γ :=
  connectedComponentIn_subset _ _ hz

theorem not_right (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {z : ℂ} (hz : z ∈ leftSide γ) :
    z ∉ closedRightSide γ := fun h => h.elim
  (fun h => Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) hz h) (left_off γ hz)

theorem not_left (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {z : ℂ} (hz : z ∈ rightSide γ) :
    z ∉ closedLeftSide γ := fun h => h.elim
  (fun h => Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) h hz) (right_off γ hz)

/-- **The right side of the whole curve.** -/
theorem full_right (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {t₀ : ℝ≥0}
    (hβ : ContinuousOn β (Icc 0 t₀)) (him : ∀ t ≤ t₀, 0 ≤ (β t).im) (hs : β 0 ∈ closedRightSide γ)
    (H : ∀ C : ℝ≥0, ∃ γ', IsProperCurve γ' ∧ (∀ t ≤ C, γ' t = γ t) ∧ ∀ t ≤ t₀, β t ∈ closedRightSide γ') :
    ∀ t ≤ t₀, β t ∈ closedRightSide γ := by
  intro t₁ ht₁
  by_contra hcon
  have hU : IsOpen (leftSide γ) := (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn
  have h1 : β t₁ ∈ leftSide γ := by
    rcases cover_sides hγ h0 (β t₁) with h | h | h
    · exact h
    · exact absurd (Or.inl h) hcon
    · exact absurd (Or.inr h) hcon
  have hβ' : ContinuousOn β (Icc 0 t₁) := hβ.mono (Icc_subset_Icc_right ht₁)
  obtain ⟨t, htt, hn, hcl, hfr⟩ := last_off hU hβ' (fun h => not_right hγ h0 h hs) h1
  have hR : IsOpen (rightSide γ) := (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn
  have h2 : β t ∈ seedRayClosure γ := by
    rcases cover_sides hγ h0 (β t) with h | h | h
    · exact absurd h hn
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ hR h
      exact absurd hz1 (Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) hz2)
    · exact h
  obtain ⟨r, hr⟩ := mem_range_of_ray h0 h2 (him t (htt.le.trans ht₁))
  obtain ⟨γ', hγ', hag, hside⟩ := H (r + 1)
  have h3 := eventually_mem_leftSide_of_eqOn hγ hγ' h0 hag (show r < r + 1 from lt_add_one r)
  rw [hr] at h3
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (hfr.and_eventually ((tendsto_right hβ' htt).eventually h3)).exists
  refine not_right hγ' ?_ (hs3 hs1) (hside s (hs2.trans ht₁))
  rw [hag 0 zero_le, h0]

/-- **The left side of the whole curve.** -/
theorem full_left (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {t₀ : ℝ≥0}
    (hβ : ContinuousOn β (Icc 0 t₀)) (him : ∀ t ≤ t₀, 0 ≤ (β t).im) (hs : β 0 ∈ closedLeftSide γ)
    (H : ∀ C : ℝ≥0, ∃ γ', IsProperCurve γ' ∧ (∀ t ≤ C, γ' t = γ t) ∧ ∀ t ≤ t₀, β t ∈ closedLeftSide γ') :
    ∀ t ≤ t₀, β t ∈ closedLeftSide γ := by
  intro t₁ ht₁
  by_contra hcon
  have hU : IsOpen (rightSide γ) := (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn
  have h1 : β t₁ ∈ rightSide γ := by
    rcases cover_sides hγ h0 (β t₁) with h | h | h
    · exact absurd (Or.inl h) hcon
    · exact h
    · exact absurd (Or.inr h) hcon
  have hβ' : ContinuousOn β (Icc 0 t₁) := hβ.mono (Icc_subset_Icc_right ht₁)
  obtain ⟨t, htt, hn, hcl, hfr⟩ := last_off hU hβ' (fun h => not_left hγ h0 h hs) h1
  have hL : IsOpen (leftSide γ) := (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn
  have h2 : β t ∈ seedRayClosure γ := by
    rcases cover_sides hγ h0 (β t) with h | h | h
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ hL h
      exact absurd hz2 (Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) hz1)
    · exact absurd h hn
    · exact h
  obtain ⟨r, hr⟩ := mem_range_of_ray h0 h2 (him t (htt.le.trans ht₁))
  obtain ⟨γ', hγ', hag, hside⟩ := H (r + 1)
  have h0' : (γ' 0).im = 0 := by rw [hag 0 zero_le, h0]
  have hr' : γ' r = γ r := hag r (le_add_of_nonneg_right zero_le)
  have h3 := eventually_mem_leftSide_of_eqOn hγ' hγ h0' (fun t ht => (hag t ht).symm)
    (show r < r + 1 from lt_add_one r)
  rw [hr', hr] at h3
  have h4 : ∀ᶠ w in 𝓝 (β t), w ∉ γ' '' Ici (r + 1) := by
    refine (isClosed_image hγ' isClosed_Ici).isOpen_compl.mem_nhds ?_
    rintro ⟨u, hu, he⟩
    rw [← hr, ← hr'] at he
    have : u = r := hγ'.2.1 he
    rw [this] at hu
    exact absurd hu (not_le.2 (lt_add_one r))
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, hs4⟩ :=
    (hfr.and_eventually ((tendsto_right hβ' htt).eventually (h3.and h4))).exists
  rcases hside s (hs2.trans ht₁) with h | h
  · exact Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) (hs3 h) hs1
  · obtain ⟨u, hu⟩ := mem_range_of_ray h0' h (him s (hs2.trans ht₁))
    rcases le_total u (r + 1) with h5 | h5
    · exact right_off γ hs1 (Or.inl ⟨u, by rw [← hag u h5, hu]⟩)
    · exact hs4 ⟨u, h5, hu⟩

/-- A point on both closed sides in the upper half plane is on the curve. -/
theorem mem_range_of_sides (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {z : ℂ} (h1 : z ∈ closedLeftSide γ)
    (h2 : z ∈ closedRightSide γ) (him : 0 ≤ z.im) : z ∈ range γ := by
  rcases h1 with h1 | h1
  · exact absurd h2 (not_right hγ h0 h1)
  · exact mem_range_of_ray h0 h1 him

end IGBlueprint.Lib.N27_4Fin
