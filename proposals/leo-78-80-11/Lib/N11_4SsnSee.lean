import IGBlueprint.Lib.N11_4SsnStp
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N12_2FinArc
import IGBlueprint.Lib.N14_1FinTrcFwdEmb

/-! # Node 11.4, `SeenPart`: what is seen from a point

`seen_eq`: components of a band depend only on the cut inside the band. `visible`: a boundary point in the closure of the seen part has a place on the line.
`mid_side`: after any path the open middle lies on the boundary of the domain of the goal. `rim_sub`, `side_sub`: smaller parts. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm

variable {A : Scheme}

/-! ### Bands -/

theorem half_op : IsOpen half := N14_1FinTrcFwd.isOpen_half

theorem mem_band {ℓ r : ℝ} {p : Sph} : p ∈ band ℓ r ↔ p ≠ pt 0 ∧ p ≠ pole ∧ |level p - ℓ| ≤ r := by
  have h0 : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty _
  show (¬(p = pole ∨ (p ≠ pt 0 ∧ ℓ + r < level p)) ∧ ¬(p = pt 0 ∨ (p ≠ pole ∧ level p < ℓ - r))) ↔ _
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    exact ⟨h2.1, h1.1, by linarith [h2.2 h1.1], by linarith [h1.2 h2.1]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩ <;> rintro (h | ⟨-, h⟩)
    · exact h2 h
    · linarith
    · exact h1 h
    · linarith

theorem mem_inner {ℓ r : ℝ} {p : Sph} (h0 : p ≠ pt 0) (h1 : p ≠ pole) (h : |level p - ℓ| < r) : p ∈ interior (band ℓ r) := by
  have hO : IsOpen ({z | low (ℓ + r) z} ∩ {z | high (ℓ - r) z}) := (N14_1.isOpen_low _).inter (N14_1.isOpen_high _)
  rw [abs_lt] at h
  refine mem_interior.2 ⟨_, ?_, hO, Or.inr ⟨h1, by linarith⟩, Or.inr ⟨h0, by linarith⟩⟩
  rintro z ⟨h2, h3⟩
  have e0 : z ≠ pt 0 := by rintro rfl; rcases h3 with h | h; exacts [OnePoint.coe_ne_infty _ h, h.1 rfl]
  have e1 : z ≠ pole := by rintro rfl; rcases h2 with h | h; exacts [OnePoint.coe_ne_infty _ h.symm, h.1 rfl]
  refine mem_band.2 ⟨e0, e1, abs_le.2 ⟨?_, ?_⟩⟩
  · rcases h3 with h | h; exacts [absurd h e1, by linarith [h.2]]
  · rcases h2 with h | h; exacts [absurd h e0, by linarith [h.2]]

/-- The band around a point near the shields of the end `e` lies in the window of the end. -/
theorem band_near {e : End} {h ℓ r H R : ℝ} (hℓ : |ℓ - e.sign * h| ≤ H) (hR : H + r < R) : band ℓ r ⊆ e.near (h - R) := by
  intro p hp
  obtain ⟨h0, h1, h2⟩ := mem_band.1 hp
  refine N12_2Fin.near_iff.2 (Or.inr ⟨h0, h1, ?_⟩)
  rw [abs_le] at hℓ h2
  cases e
  · show h - R < -1 * level p
    change -H ≤ ℓ - -1 * h ∧ ℓ - -1 * h ≤ H at hℓ
    linarith [hℓ.1, hℓ.2, h2.1, h2.2]
  · show h - R < 1 * level p
    change -H ≤ ℓ - 1 * h ∧ ℓ - 1 * h ≤ H at hℓ
    linarith [hℓ.1, hℓ.2, h2.1, h2.2]

theorem near_mono {e : End} {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := fun p hp => by
  rcases N12_2Fin.near_iff.1 hp with h1 | ⟨h1, h2, h3⟩
  · exact N12_2Fin.near_iff.2 (Or.inl h1)
  · exact N12_2Fin.near_iff.2 (Or.inr ⟨h1, h2, h.trans_lt h3⟩)

/-! ### Seen parts -/

theorem seen_sub (U : Region) (c : Sph) (r : ℝ) : seenOf U c r ⊆ U ∩ band (level c) r := connectedComponentIn_subset _ _

theorem self_seen {U : Region} {c : Sph} {r : ℝ} (hc : c ∈ U) (h0 : c ≠ pt 0) (h1 : c ≠ pole) (hr : 0 < r) : c ∈ seenOf U c r :=
  mem_connectedComponentIn ⟨hc, mem_band.2 ⟨h0, h1, by rw [sub_self, abs_zero]; exact hr.le⟩⟩

theorem seen_mono {U U' : Region} {c : Sph} {r r' : ℝ} (hU : U ⊆ U') (hr : r ≤ r') : seenOf U c r ⊆ seenOf U' c r' :=
  connectedComponentIn_mono c (inter_subset_inter hU fun _ hp => mem_band.2
    ⟨(mem_band.1 hp).1, (mem_band.1 hp).2.1, (mem_band.1 hp).2.2.trans hr⟩)

/-- A connected part of the band which contains the point is seen. -/
theorem seen_of {U : Region} {c : Sph} {r : ℝ} {G : Set Sph} (hG : IsPreconnected G) (hc : c ∈ G) (h : G ⊆ U) (hb : G ⊆ band (level c) r) :
    G ⊆ seenOf U c r := hG.subset_connectedComponentIn hc (subset_inter h hb)

/-- **Components of cuts which agree in the band.** -/
theorem seen_eq {K K' : Set Sph} {U U' : Region} {c : Sph} {r : ℝ} (hU : IsComp (half \ K) U) (hU' : IsComp (half \ K') U') (hc : c ∈ U) (hc' : c ∈ U')
    (h : K ∩ band (level c) r = K' ∩ band (level c) r) : seenOf U c r = seenOf U' c r := by
  have key : ∀ {K K' : Set Sph} {U U' : Region}, IsComp (half \ K) U → IsComp (half \ K') U' → c ∈ U → c ∈ U' →
      K ∩ band (level c) r = K' ∩ band (level c) r → seenOf U c r ⊆ seenOf U' c r := by
    intro K K' U U' hU hU' hc hc' h
    by_cases hb : c ∈ band (level c) r
    swap
    · rw [seenOf, connectedComponentIn_eq_empty fun h => hb h.2]; exact empty_subset _
    have hs := seen_sub U c r
    refine seen_of isPreconnected_connectedComponentIn (mem_connectedComponentIn ⟨hc, hb⟩) ?_ (hs.trans inter_subset_right)
    obtain ⟨z, hz, rfl⟩ := hU
    obtain ⟨z', hz', rfl⟩ := hU'
    rw [connectedComponentIn_eq hc']
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ⟨hc, hb⟩) fun p hp => ?_
    have h1 := hs hp
    have h2 := connectedComponentIn_subset _ _ h1.1
    exact ⟨h2.1, fun h3 => h2.2 (h.symm.subset ⟨h3, h1.2⟩).1⟩
  exact Subset.antisymm (key hU hU' hc hc' h) (key hU' hU hc' hc h.symm)

theorem comp_sub {K : Set Sph} {U : Region} (h : IsComp (half \ K) U) : U ⊆ half \ K := by
  obtain ⟨z, hz, rfl⟩ := h; exact connectedComponentIn_subset _ _

theorem comp_conn {K : Set Sph} {U : Region} (h : IsComp (half \ K) U) : IsPreconnected U := by
  obtain ⟨z, hz, rfl⟩ := h; exact isPreconnected_connectedComponentIn

/-- A connected set off the cut which meets the component lies in it. -/
theorem comp_max {K G : Set Sph} {U : Region} (h : IsComp (half \ K) U) (hG : IsPreconnected G) (hs : G ⊆ half \ K) (hm : (G ∩ U).Nonempty) : G ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨p, h1, h2⟩ := hm
  rw [connectedComponentIn_eq h2]
  exact hG.subset_connectedComponentIn h1 hs

/-! ### Places on the line -/

/-- **A boundary point in the closure of a part of the domain has a place on the line.** -/
theorem visible {f : SphereMap} {U O : Region} (hf : Extended f half U) (hO : O ⊆ U) {q : Sph} (hq : q ∈ closure O) (hU : q ∉ U) (hp : q ≠ f pole) :
    ∃ v : ℝ, (𝓝[half ∩ f ⁻¹' O] realPt v).NeBot ∧ f (realPt v) = q := by
  set S := closure (half ∩ f ⁻¹' O) with hS
  have hSh : S ⊆ closure half := closure_mono inter_subset_left
  have hK : IsClosed (f '' S) := (isClosed_closure.isCompact.image_of_continuousOn (hf.2.mono hSh)).isClosed
  have h1 : O ⊆ f '' S := fun p hp => by
    obtain ⟨w, hw, rfl⟩ := hf.1.2.2.1.surjOn (hO hp)
    exact ⟨w, subset_closure ⟨hw, hp⟩, rfl⟩
  obtain ⟨w, hw, e⟩ := closure_minimal h1 hK hq
  rcases N14_1FinTrcFwd.half_cases (hSh hw) with h | rfl | ⟨v, rfl⟩
  · exact absurd (e ▸ hf.1.2.2.1.mapsTo h) hU
  · exact absurd e.symm hp
  · exact ⟨v, mem_closure_iff_nhdsWithin_neBot.1 hw, e⟩

theorem sees_of {g : ChordData} {O B : Set Sph} {c q : Sph} {r : ℝ} (hf : Extended g.f half g.region) (hO : O ⊆ g.region) (hq : q ∈ closure O)
    (hU : q ∉ g.region) (hp : q ≠ g.goal) (hi : q ∈ interior (band (level c) r)) (hB : q ∈ B) : Sees g O c r B := by
  obtain ⟨v, h1, h2⟩ := visible hf hO hq hU hp
  exact ⟨v, h1, h2.symm ▸ hi, h2.symm ▸ hB⟩

/-! ### Smaller parts -/

section
variable {g g' : ChordData} {O O₁ : Region} {c : Sph} {r r₁ k : ℝ}

theorem inner_mono (h : r₁ ≤ r) : interior (band (level c) r₁) ⊆ interior (band (level c) r) :=
  interior_mono fun _ hp => mem_band.2 ⟨(mem_band.1 hp).1, (mem_band.1 hp).2.1, (mem_band.1 hp).2.2.trans h⟩

/-- The place of a point which is seen from the smaller part. -/
theorem place_sub (hP : Places g g' O c r) (hO : O₁ ⊆ O) (hr : r₁ ≤ r) {v v' : ℝ} (hn : (𝓝[half ∩ g.f ⁻¹' O₁] realPt v).NeBot)
    (hi : g.f (realPt v) ∈ interior (band (level c) r₁)) (ht : Tendsto (InverseOn g'.f half ∘ g.f) (𝓝[half ∩ g.f ⁻¹' O₁] realPt v) (𝓝 (realPt v'))) :
    (𝓝[half ∩ g.f ⁻¹' O] realPt v).NeBot ∧ g.f (realPt v) ∈ interior (band (level c) r) ∧
      Tendsto (InverseOn g'.f half ∘ g.f) (𝓝[half ∩ g.f ⁻¹' O] realPt v) (𝓝 (realPt v')) := by
  have hle : 𝓝[half ∩ g.f ⁻¹' O₁] realPt v ≤ 𝓝[half ∩ g.f ⁻¹' O] realPt v := nhdsWithin_mono _ (inter_subset_inter_right _ (preimage_mono hO))
  have h1 := hn.mono hle
  obtain ⟨w, hw⟩ := hP v h1 (inner_mono hr hi)
  have := tendsto_nhds_unique ht (hw.mono_left hle)
  exact ⟨h1, inner_mono hr hi, this ▸ hw⟩

theorem rim_sub (hP : Places g g' O c r) (h : SameRim k c r O g g') (hO : O₁ ⊆ O) (hr : r₁ ≤ r) : SameRim k c r₁ O₁ g g' := by
  refine ⟨fun v v' hn hi ht m m' => ?_, fun v₁ v₂ v₁' v₂' n₁ n₂ i₁ i₂ t₁ t₂ hlt => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := place_sub hP hO hr hn hi ht
    exact h.1 v v' a1 a2 a3 m m'
  · obtain ⟨a1, a2, a3⟩ := place_sub hP hO hr n₁ i₁ t₁
    obtain ⟨b1, b2, b3⟩ := place_sub hP hO hr n₂ i₂ t₂
    exact h.2 v₁ v₂ v₁' v₂' a1 b1 a2 b2 a3 b3 hlt

theorem side_sub (hP : Places g g' O c r) (h : SameSide c r O g g') (hO : O₁ ⊆ O) (hr : r₁ ≤ r) : SameSide c r₁ O₁ g g' := by
  intro v v' hn hi ht m m'
  obtain ⟨a1, a2, a3⟩ := place_sub hP hO hr hn hi ht
  exact h v v' a1 a2 a3 m m'

end

end IGBlueprint.Lib.N11_4Ssn
