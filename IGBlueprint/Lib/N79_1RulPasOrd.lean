import IGBlueprint.Lib.N29_5FinCell

/-!
# Step 1b of 79.1, `PassStep`: a path between two ordered lines meets the contacts in order

`F` below `K`, two proper lines with a common beginning. A path `P` in the closed region `Mid F K` between them starts at the common point `F 0`.
`pass_line`: if `P` is at the contact `F s'` at time `v`, it has met each earlier contact before. `pass_far`: if `P` is to the right of `ρ` at time
`v`, and all contacts are to the left of `ρ` together with the pieces of the lines before them, then `P` has met all contacts before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin

/-- The closed region between two lines. -/
def Mid (F K : ℝ → ℂ) : Set ℂ := {z | z ∉ downSet F ∧ z ∉ upSet K}

variable {F K P : ℝ → ℂ} {v ρ : ℝ}

theorem line_range_mid {t : ℝ} (hF : ProperLine F) (hb : Below F K) : F t ∈ Mid F K :=
  ⟨(range_notMem_sides hF t).2, hb.down hF t⟩

theorem mid_cases (hF : ProperLine F) (hK : ProperLine K) {z : ℂ} (hz : z ∈ Mid F K) : z ∈ range F ∨ z ∈ range K ∨ z ∈ Gap F K := by
  by_cases h1 : z ∈ upSet F
  · by_cases h2 : z ∈ downSet K
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (mem_range_of_notMem hK hz.2 h2))
  · exact Or.inl (mem_range_of_notMem hF h1 hz.1)

theorem lineArc_adm {k : ℝ → ℂ} (h : ∀ t, k t ∈ Mid F K) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : lineArc k x ∈ Adm F K := by
  rcases Icc_cases hx with rfl | rfl | h'
  · rw [lineArc_zero]; exact neg_one_mem_Adm
  · rw [lineArc_one]; exact one_mem_Adm
  · rw [lineArc_mid h']; exact pk_mem_Adm (h _).2 (h _).1

/-- A point of a final arc of a line. -/
theorem mem_final {k : ℝ → ℂ} {o : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) {z : ℂ} (h : pk z ∈ lineArc k '' Icc o 1) :
    ∃ s, lt o ≤ s ∧ k s = z := by
  obtain ⟨t, ht, he⟩ := h
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ⟨ho.1.le.trans ht.1, ht.2⟩ (he ▸ pk_mem z)
  rw [lineArc_mid ht1] at he
  exact ⟨lt t, lt_strictMono.monotoneOn ho ht1 ht.1, pk_injective he⟩

/-- The path `P`, continued by a set `Y` which reaches the right end. -/
theorem pass_core (hF : ProperLine F) (hK : ProperLine K) (hb : Below F K) (hv : 0 ≤ v) (hc : ContinuousOn P (Icc 0 v)) (h0 : P 0 = F 0)
    (hin : ∀ t ∈ Icc 0 v, P t ∈ Mid F K) {Y : Set ℂ} (hY : IsPathConnected Y) (h1 : (1 : ℂ) ∈ Y) (hPv : pk (P v) ∈ Y) (hYA : Y ⊆ Adm F K)
    {s : ℝ} (hs : 0 ≤ s) (hsK : F s ∈ range K) (hne : pk (F s) ∉ Y) : ∃ u ∈ Icc 0 v, P u = F s := by
  obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt 0
  have c1 : IsPathConnected (lineArc F '' Icc 0 o) := pathConnected_arc hF le_rfl ho.1.le ho.2.le
  have c2 : IsPathConnected ((fun t => pk (P t)) '' Icc 0 v) :=
    ((convex_Icc 0 v).isPathConnected ⟨0, le_rfl, hv⟩).image' (continuous_pk.comp_continuousOn hc)
  have hW : IsPathConnected ((lineArc F '' Icc 0 o ∪ (fun t => pk (P t)) '' Icc 0 v) ∪ Y) :=
    (c1.union c2 ⟨pk (F 0), ⟨o, ⟨ho.1.le, le_rfl⟩, by rw [lineArc_mid ho, ho']⟩, ⟨0, ⟨le_rfl, hv⟩, by simp only [h0]⟩⟩).union hY
      ⟨pk (P v), Or.inr ⟨v, ⟨hv, le_rfl⟩, rfl⟩, hPv⟩
  have hm := hit hF hK hW (Or.inl (Or.inl ⟨0, ⟨le_rfl, ho.1.le⟩, lineArc_zero⟩)) (Or.inr h1) (by
    rintro w ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hw)
    · exact lineArc_adm (fun t => line_range_mid hF hb) ⟨ht.1, ht.2.trans ho.2.le⟩
    · exact pk_mem_Adm (hin t ht).2 (hin t ht).1
    · exact hYA hw) ⟨s, rfl⟩ hsK
  rcases hm with (⟨t, ht, he⟩ | ⟨t, ht, he⟩) | h
  · have ht1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ⟨ht.1, ht.2.trans ho.2.le⟩ (he ▸ pk_mem _)
    rw [lineArc_mid ht1] at he
    have h2 := hF.inj (pk_injective he)
    have h3 := lt_strictMono.monotoneOn ht1 ho ht.2
    rw [h2, ho'] at h3
    exact ⟨0, ⟨le_rfl, hv⟩, by rw [h0, le_antisymm h3 hs]⟩
  · exact ⟨t, ht, pk_injective he⟩
  · exact absurd h hne

/-- **Contacts before a contact.** -/
theorem pass_line (hF : ProperLine F) (hK : ProperLine K) (hb : Below F K) (hv : 0 ≤ v) (hc : ContinuousOn P (Icc 0 v)) (h0 : P 0 = F 0)
    (hin : ∀ t ∈ Icc 0 v, P t ∈ Mid F K) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (hsK : F s ∈ range K) (hPv : P v = F s') :
    ∃ u ∈ Icc 0 v, P u = F s := by
  rcases hss.eq_or_lt with rfl | hss
  · exact ⟨v, ⟨hv, le_rfl⟩, hPv⟩
  obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt s'
  refine pass_core hF hK hb hv hc h0 hin (pathConnected_arc hF ho.1.le ho.2.le le_rfl) ⟨1, ⟨ho.2.le, le_rfl⟩, lineArc_one⟩
    ⟨o, ⟨le_rfl, ho.2.le⟩, by rw [lineArc_mid ho, ho', hPv]⟩ ?_ hs hsK ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact lineArc_adm (fun t => line_range_mid hF hb) ⟨ho.1.le.trans ht.1, ht.2⟩
  · intro h
    obtain ⟨u, hu, he⟩ := mem_final ho h
    rw [hF.inj he, ho'] at hu
    exact absurd hss (not_lt.2 hu)

/-- Going to the right off the lines one stays in the gap. -/
theorem gap_run (hF : ProperLine F) (hK : ProperLine K) {z : ℂ} (hz : z ∈ Gap F K) {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hoff : ∀ r ∈ S, z + (r : ℂ) ∉ range F ∧ z + (r : ℂ) ∉ range K) : ∀ r ∈ S, z + (r : ℂ) ∈ Gap F K := by
  have hc : IsPreconnected ((fun r : ℝ => z + (r : ℂ)) '' S) := hS.image _ (by fun_prop)
  have hz' : z ∈ (fun r : ℝ => z + (r : ℂ)) '' S := ⟨0, h0, by simp⟩
  have sF := hF.sides
  have sK := hK.sides
  have g1 := hc.subset_left_of_subset_union sF.1 sF.2.1 sF.2.2.1 (by
    rintro _ ⟨r, hr, rfl⟩; rw [sF.2.2.2.1]; exact (hoff r hr).1) ⟨z, hz', hz.1⟩
  have g2 := hc.subset_right_of_subset_union sK.1 sK.2.1 sK.2.2.1 (by
    rintro _ ⟨r, hr, rfl⟩; rw [sK.2.2.2.1]; exact (hoff r hr).2) ⟨z, hz', hz.2⟩
  exact fun r hr => ⟨g1 ⟨r, hr, rfl⟩, g2 ⟨r, hr, rfl⟩⟩

theorem proper_ray (z : ℂ) : ProperLine fun t : ℝ => z + (t : ℂ) := by
  refine ⟨by fun_prop, fun a b h => ?_, ?_, ?_⟩
  · have := add_left_cancel h; exact_mod_cast this
  · exact (tendsto_atBot_add_const_left _ z.re tendsto_id).congr fun t => by simp
  · exact (tendsto_atTop_add_const_left _ z.re tendsto_id).congr fun t => by simp

theorem closed_line (hF : ProperLine F) : IsClosed (range F) := by
  rw [← isOpen_compl_iff, ← hF.sides.2.2.2.1]; exact hF.sides.1.union hF.sides.2.1

/-- **All contacts are before a point which is far to the right.** -/
theorem pass_far (hF : ProperLine F) (hK : ProperLine K) (hb : Below F K) (hv : 0 ≤ v) (hc : ContinuousOn P (Icc 0 v)) (h0 : P 0 = F 0)
    (hin : ∀ t ∈ Icc 0 v, P t ∈ Mid F K) (hneg : ∀ t < 0, (F t).re < 0) (hnegK : ∀ t < 0, (K t).re < 0) (hρ : 0 ≤ ρ)
    (cap : ∀ s u, 0 ≤ s → F s = K u → (∀ t ∈ Icc 0 s, (F t).re ≤ ρ) ∧ ∀ t ∈ Icc 0 u, (K t).re ≤ ρ)
    (hfar : ρ < (P v).re) {s : ℝ} (hs : 0 ≤ s) (hsK : F s ∈ range K) : ∃ u ∈ Icc 0 v, P u = F s := by
  obtain ⟨w, hw⟩ := hsK
  obtain ⟨cF, cK⟩ := cap s w hs hw.symm
  have hsρ : (F s).re ≤ ρ := cF s ⟨hs, le_rfl⟩
  -- the final arcs of the two lines from a far point
  have endF : ∀ t, ρ < (F t).re → ∃ Y : Set ℂ, IsPathConnected Y ∧ (1 : ℂ) ∈ Y ∧ pk (F t) ∈ Y ∧ Y ⊆ Adm F K ∧ pk (F s) ∉ Y := by
    intro t ht
    obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt t
    refine ⟨_, pathConnected_arc hF ho.1.le ho.2.le le_rfl, ⟨1, ⟨ho.2.le, le_rfl⟩, lineArc_one⟩,
      ⟨o, ⟨le_rfl, ho.2.le⟩, by rw [lineArc_mid ho, ho']⟩, ?_, fun h => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact lineArc_adm (fun t => line_range_mid hF hb) ⟨ho.1.le.trans ht.1, ht.2⟩
    · obtain ⟨u, hu, he⟩ := mem_final ho h
      rw [hF.inj he, ho'] at hu
      have h1 : 0 ≤ t := by by_contra h; have := hneg t (not_le.1 h); linarith
      linarith [cF t ⟨h1, hu⟩]
  have endK : ∀ t, ρ < (K t).re → ∃ Y : Set ℂ, IsPathConnected Y ∧ (1 : ℂ) ∈ Y ∧ pk (K t) ∈ Y ∧ Y ⊆ Adm F K ∧ pk (F s) ∉ Y := by
    intro t ht
    obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt t
    refine ⟨_, pathConnected_arc hK ho.1.le ho.2.le le_rfl, ⟨1, ⟨ho.2.le, le_rfl⟩, lineArc_one⟩,
      ⟨o, ⟨le_rfl, ho.2.le⟩, by rw [lineArc_mid ho, ho']⟩, ?_, fun h => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact lineArc_adm (fun t => ⟨hb.up hK t, (range_notMem_sides hK t).1⟩) ⟨ho.1.le.trans ht.1, ht.2⟩
    · obtain ⟨u, hu, he⟩ := mem_final ho h
      rw [hK.inj (he.trans hw.symm), ho'] at hu
      have h1 : 0 ≤ t := by by_contra h; have := hnegK t (not_le.1 h); linarith
      linarith [cK t ⟨h1, hu⟩]
  suffices h : ∃ Y : Set ℂ, IsPathConnected Y ∧ (1 : ℂ) ∈ Y ∧ pk (P v) ∈ Y ∧ Y ⊆ Adm F K ∧ pk (F s) ∉ Y by
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ := h
    exact pass_core hF hK hb hv hc h0 hin y1 y2 y3 y4 hs ⟨w, hw⟩ y5
  set z := P v with hz
  rcases mid_cases hF hK (hin v ⟨hv, le_rfl⟩) with ⟨t, ht⟩ | ⟨t, ht⟩ | hG
  · rw [← hz] at ht; rw [← ht] at hfar ⊢; exact endF t hfar
  · rw [← hz] at ht; rw [← ht] at hfar ⊢; exact endK t hfar
  have re : ∀ r : ℝ, (z + (r : ℂ)).re = z.re + r := fun r => by simp
  have gapAdm : ∀ {x}, x ∈ Gap F K → pk x ∈ Adm F K := fun hx =>
    pk_mem_Adm (fun h => Set.disjoint_left.1 hK.sides.2.2.1 h hx.2) (fun h => Set.disjoint_left.1 hF.sides.2.2.1 hx.1 h)
  set T : Set ℝ := Ici 0 ∩ (fun r : ℝ => z + (r : ℂ)) ⁻¹' (range F ∪ range K) with hT
  have hTc : IsClosed T := isClosed_Ici.inter (((closed_line hF).union (closed_line hK)).preimage (by fun_prop))
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · have hall := gap_run hF hK hG (S := Ici 0) isPreconnected_Ici (mem_Ici.2 le_rfl) fun r hr =>
      ⟨fun h => (hTe ▸ (⟨hr, Or.inl h⟩ : r ∈ T) : r ∈ (∅ : Set ℝ)), fun h => (hTe ▸ (⟨hr, Or.inr h⟩ : r ∈ T) : r ∈ (∅ : Set ℝ))⟩
    obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt 0
    refine ⟨_, pathConnected_arc (proper_ray z) ho.1.le ho.2.le le_rfl, ⟨1, ⟨ho.2.le, le_rfl⟩, lineArc_one⟩,
      ⟨o, ⟨le_rfl, ho.2.le⟩, by rw [lineArc_mid ho, ho']; simp⟩, ?_, fun h => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h
      · rw [lineArc_one]; exact one_mem_Adm
      · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ho.1.trans_le ht.1, h⟩
        rw [lineArc_mid ht1]
        exact gapAdm (hall _ (ho' ▸ lt_strictMono.monotoneOn ho ht1 ht.1))
    · obtain ⟨u, hu, he⟩ := mem_final ho h
      rw [ho'] at hu
      rw [← he, re] at hsρ; linarith
  · have hbd : BddBelow T := ⟨0, fun r hr => hr.1⟩
    have hr := hTc.csInf_mem hTn hbd
    set r := sInf T
    have hr0 : 0 ≤ r := hr.1
    have hlow : ∀ r' ∈ Ico 0 r, z + (r' : ℂ) ∉ range F ∧ z + (r' : ℂ) ∉ range K := fun r' hr' =>
      ⟨fun h => absurd (csInf_le hbd (⟨hr'.1, Or.inl h⟩ : r' ∈ T)) (not_le.2 hr'.2),
        fun h => absurd (csInf_le hbd (⟨hr'.1, Or.inr h⟩ : r' ∈ T)) (not_le.2 hr'.2)⟩
    have hrp : 0 < r := by
      rcases hr0.eq_or_lt with h | h
      · exfalso
        have h2 := hr.2
        rw [← h] at h2
        rcases h2 with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact (range_notMem_sides hF t).1 (by rw [ht]; simpa using hG.1)
        · exact (range_notMem_sides hK t).2 (by rw [ht]; simpa using hG.2)
      · exact h
    have hall := gap_run hF hK hG isPreconnected_Ico ⟨le_rfl, hrp⟩ hlow
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ : ∃ Y : Set ℂ, IsPathConnected Y ∧ (1 : ℂ) ∈ Y ∧ pk (z + (r : ℂ)) ∈ Y ∧ Y ⊆ Adm F K ∧ pk (F s) ∉ Y := by
      have h3 : ρ < (z + (r : ℂ)).re := by rw [re]; linarith
      rcases hr.2 with ⟨t, ht⟩ | ⟨t, ht⟩
      · have ht : F t = z + (r : ℂ) := ht
        rw [← ht] at h3 ⊢; exact endF t h3
      · have ht : K t = z + (r : ℂ) := ht
        rw [← ht] at h3 ⊢; exact endK t h3
    have c2 : IsPathConnected ((fun t : ℝ => pk (z + (t : ℂ))) '' Icc 0 r) :=
      ((convex_Icc 0 r).isPathConnected ⟨0, le_rfl, hr0⟩).image' (continuous_pk.comp (by fun_prop)).continuousOn
    refine ⟨(fun t : ℝ => pk (z + (t : ℂ))) '' Icc 0 r ∪ Y, c2.union y1 ⟨_, ⟨r, ⟨hr0, le_rfl⟩, rfl⟩, y3⟩, Or.inr y2,
      Or.inl ⟨0, ⟨le_rfl, hr0⟩, by simp⟩, ?_, ?_⟩
    · rintro _ (⟨t, ht, rfl⟩ | h)
      · rcases ht.2.eq_or_lt with h | h
        · rw [h]; exact y4 y3
        · exact gapAdm (hall t ⟨ht.1, h⟩)
      · exact y4 h
    · rintro (⟨t, ht, he⟩ | h)
      · have he := pk_injective he
        rw [← he, re] at hsρ; linarith [ht.1]
      · exact y5 h

end IGBlueprint.Lib.N79_1RulPas
