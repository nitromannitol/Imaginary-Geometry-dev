import IGBlueprint.Lib.N79_1RulPasOrd

/-!
# Step 1b of 79.1, `PassStep`: the bounded regions between two lines

`Two F K M ρ σ`: two ordered lines with a common beginning, `σ` the time of the last contact, everything before it to the left of `ρ < M`.
`Room F K s s' W`: `W` is the region between the contacts `F s` and `F s'`, which are consecutive.
`region_cases`: a component of the gap is a room, or its closure contains no contact but the last. `room_exists`: a room between any two
consecutive contacts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin

structure Two (F K : ℝ → ℂ) (M ρ σ : ℝ) : Prop where
  pF : ProperLine F
  pK : ProperLine K
  below : Below F K
  same : ∀ t ≤ 0, F t = K t
  neg : ∀ t < 0, (F t).re < 0
  gap : ∀ z ∈ Gap F K, 0 < z.re
  pos : 0 ≤ σ
  meet : F σ ∈ range K
  last : ∀ s, F s ∈ range K → s ≤ σ
  ρ0 : 0 ≤ ρ
  ρM : ρ < M
  cap : ∀ s u, 0 ≤ s → F s = K u → (∀ t ∈ Icc 0 s, (F t).re ≤ ρ) ∧ ∀ t ∈ Icc 0 u, (K t).re ≤ ρ

variable {F K : ℝ → ℂ} {M ρ σ a b c d s s' : ℝ}

/-- The region between two consecutive contacts. -/
def Room (F K : ℝ → ℂ) (s s' : ℝ) (W : Set ℂ) : Prop :=
  ∃ a b c d, Cell F K a b c d ∧ a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ lt a = s ∧ lt b = s' ∧ W = pk ⁻¹' jordanIn (loop F K a b c d)

/-- A contact in the closure of a region is one of its two ends. -/
theorem cell_contact (hF : ProperLine F) (hK : ProperLine K) (hb : Below F K) (C : Cell F K a b c d) {t : ℝ}
    (h : F t ∈ closure (pk ⁻¹' jordanIn (loop F K a b c d))) (hK' : F t ∈ range K) :
    (a ∈ Ioo (0 : ℝ) 1 ∧ t = lt a) ∨ (b ∈ Ioo (0 : ℝ) 1 ∧ t = lt b) := by
  have hJ := C.jordan hF hK
  have h2 : closure (pk ⁻¹' jordanIn (loop F K a b c d)) ⊆ pk ⁻¹' (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
    have h3 : IsClosed (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  obtain ⟨v, hv⟩ := hK'
  obtain ⟨x, hx, hx'⟩ := N29_5Fin.exists_lt t
  obtain ⟨y, hy, hy'⟩ := N29_5Fin.exists_lt v
  have ex : lineArc F x = pk (F t) := by rw [lineArc_mid hx, hx']
  have ey : lineArc K y = pk (F t) := by rw [lineArc_mid hy, hy', hv]
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hloop : pk (F t) ∈ loop F K a b c d := by
    rcases h2 h with h | h
    · exact absurd (pk_image_iff.1 (C.inside_gap hF hK hb h)).1 (range_notMem_sides hF t).1
    · exact h
  have hab : x ∈ Icc a b := by
    rcases hloop with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
    · rwa [← lineArc_injOn hF (C.sIcc hr) hxI (he.trans ex.symm)]
    · have h4 := lineArc_injOn hK (C.tIcc hr) hyI (he.trans ey.symm)
      rw [h4] at hr
      constructor
      · by_contra h
        exact absurd hr.1 (not_le.2 (contact_lt hF hK hb hxI hyI C.s0I C.t0I (ex.trans ey.symm) C.opening (not_le.1 h)))
      · by_contra h
        exact absurd hr.2 (not_le.2 (contact_lt hF hK hb C.s1I C.t1I hxI hyI C.closing (ex.trans ey.symm) (not_le.1 h)))
  rcases hab.1.eq_or_lt with h | h
  · exact Or.inl (h ▸ ⟨hx, hx'.symm⟩)
  rcases hab.2.eq_or_lt with h' | h'
  · exact Or.inr (h' ▸ ⟨hx, hx'.symm⟩)
  · exact absurd (ex.trans ey.symm) (C.free x ⟨h, h'⟩ y hyI)

namespace Two

variable (T : Two F K M ρ σ)
include T

/-- A region does not begin on the common beginning. -/
theorem cell_start (C : Cell F K a b c d) : a ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ lt a := by
  obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt 0
  have key : o ≤ a := by
    by_contra h
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min C.slt (not_le.1 h))
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨C.s0.trans_lt hm1, (hm2.trans_le (min_le_right _ _)).trans ho.2⟩
    refine C.free m ⟨hm1, hm2.trans_le (min_le_left _ _)⟩ m ⟨hmI.1.le, hmI.2.le⟩ ?_
    rw [lineArc_mid hmI, lineArc_mid hmI, T.same]
    exact ho' ▸ (lt_strictMono hmI ho (hm2.trans_le (min_le_right _ _))).le
  have h1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ho.1.trans_le key, C.slt.trans_le C.s1⟩
  exact ⟨h1, ho' ▸ lt_strictMono.monotoneOn ho h1 key⟩

theorem cell_c (C : Cell F K a b c d) : c ∈ Ioo (0 : ℝ) 1 ∧ F (lt a) = K (lt c) := by
  have h1 := (T.cell_start C).1
  have h2 : c ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.t0I (C.opening ▸ lineArc_mem h1)
  have h3 := C.opening
  rw [lineArc_mid h1, lineArc_mid h2] at h3
  exact ⟨h2, pk_injective h3⟩

omit T in
theorem cell_d (C : Cell F K a b c d) (hb : b ∈ Ioo (0 : ℝ) 1) : d ∈ Ioo (0 : ℝ) 1 ∧ F (lt b) = K (lt d) := by
  have h2 : d ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.t1I (C.closing ▸ lineArc_mem hb)
  have h3 := C.closing
  rw [lineArc_mid hb, lineArc_mid h2] at h3
  exact ⟨h2, pk_injective h3⟩

omit T in
theorem cell_free (C : Cell F K a b c d) (ha : a ∈ Ioo (0 : ℝ) 1) {t : ℝ} (h1 : lt a < t) (h2 : b ∈ Ioo (0 : ℝ) 1 → t < lt b) :
    F t ∉ range K := by
  rintro ⟨v, hv⟩
  obtain ⟨x, hx, rfl⟩ := N29_5Fin.exists_lt t
  obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt v
  refine C.free x ⟨(lt_strictMono.lt_iff_lt ha hx).1 h1, ?_⟩ y ⟨hy.1.le, hy.2.le⟩ (by rw [lineArc_mid hx, lineArc_mid hy, hv])
  rcases C.s1.eq_or_lt with h | h
  · rw [h]; exact hx.2
  · have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨C.s0.trans_lt C.slt, h⟩
    exact (lt_strictMono.lt_iff_lt hx hb).1 (h2 hb)

/-- A region with two ends is to the left of `ρ`. -/
theorem cell_left (C : Cell F K a b c d) (hb : b ∈ Ioo (0 : ℝ) 1) : ∀ z ∈ pk ⁻¹' jordanIn (loop F K a b c d), z.re ≤ ρ := by
  intro z hz
  have hJ := C.jordan T.pF T.pK
  obtain ⟨ha, ha0⟩ := T.cell_start C
  obtain ⟨hc, hc'⟩ := T.cell_c C
  obtain ⟨hd, hd'⟩ := cell_d C hb
  have hbt : 0 ≤ lt b := ha0.trans (lt_strictMono ha hb C.slt).le
  obtain ⟨cF, cK⟩ := T.cap _ _ hbt hd'
  have hc0 : 0 ≤ lt c := by
    by_contra h
    rw [← T.same _ (not_le.1 h).le] at hc'
    have := T.pF.inj hc'; linarith [not_le.1 h]
  have hdiam : loop F K a b c d ⊆ Diam := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact lineArc_mem ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    · exact lineArc_mem ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
  have hcont : Continuous fun r : ℝ => pk (z + (r : ℂ)) := continuous_pk.comp (by fun_prop)
  obtain ⟨r, hr, hrJ⟩ : ∃ r : ℝ, 0 ≤ r ∧ pk (z + (r : ℂ)) ∈ loop F K a b c d := by
    by_contra hne
    push Not at hne
    have h1 : (fun r : ℝ => pk (z + (r : ℂ))) '' Ici 0 ⊆ jordanIn (loop F K a b c d) :=
      InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (isPreconnected_Ici.image _ hcont.continuousOn)
        (Set.disjoint_left.2 (by rintro _ ⟨r, hr, rfl⟩; exact hne r hr)) ⟨_, ⟨0, mem_Ici.2 le_rfl, rfl⟩, by simpa using hz⟩
    have h2 : Tendsto (fun r : ℝ => pk (z + (r : ℂ))) atTop (𝓝 1) :=
      tendsto_pk_right (by simpa using tendsto_atTop_add_const_left _ z.re tendsto_id)
    have h3 : (1 : ℂ) ∈ closure (jordanIn (loop F K a b c d)) :=
      mem_closure_of_tendsto h2 ((eventually_ge_atTop 0).mono fun r hr => h1 ⟨r, hr, rfl⟩)
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h3
    rcases h3 with h3 | h3
    · exact one_notMem_Diam (C.inside_Diam h3)
    · exact one_notMem_Diam (hdiam h3)
  have h4 : (z + (r : ℂ)).re ≤ ρ := by
    rcases hrJ with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
      rw [lineArc_mid ht1] at he
      rw [← pk_injective he]
      exact cF _ ⟨ha0.trans (lt_strictMono.monotoneOn ha ht1 ht.1), lt_strictMono.monotoneOn ht1 hb ht.2⟩
    · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
      rw [lineArc_mid ht1] at he
      rw [← pk_injective he]
      exact cK _ ⟨hc0.trans (lt_strictMono.monotoneOn hc ht1 ht.1), lt_strictMono.monotoneOn ht1 hd ht.2⟩
  simp at h4; linarith

/-- **The components of the gap.** -/
theorem region_cases {z : ℂ} (hz : z ∈ Gap F K) : (∃ s s', Room F K s s' (connectedComponentIn (Gap F K) z)) ∨
    ∀ t, F t ∈ closure (connectedComponentIn (Gap F K) z) → F t ∈ range K → t = σ := by
  obtain ⟨a, b, c, d, C, hz', -⟩ := exists_cell T.pF T.pK T.below hz
  rw [C.comp_eq T.pF T.pK T.below hz']
  obtain ⟨ha, ha0⟩ := T.cell_start C
  by_cases hb : b ∈ Ioo (0 : ℝ) 1
  · exact Or.inl ⟨_, _, a, b, c, d, C, ha, hb, rfl, rfl, rfl⟩
  · right
    intro t ht htK
    rcases cell_contact T.pF T.pK T.below C ht htK with ⟨-, h⟩ | ⟨h, -⟩
    · refine le_antisymm (T.last t htK) (not_lt.1 fun h1 => ?_)
      exact cell_free C ha (h ▸ h1) (fun h => absurd h hb) T.meet
    · exact absurd h hb

theorem room_exists (hs : 0 ≤ s) (hss : s < s') (h1 : F s ∈ range K) (h2 : F s' ∈ range K) (h3 : ∀ t ∈ Ioo s s', F t ∉ range K) :
    ∃ W, Room F K s s' W := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  obtain ⟨a, ha, rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨b, hb, rfl⟩ := N29_5Fin.exists_lt s'
  obtain ⟨c, hc, rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨d, hd, rfl⟩ := N29_5Fin.exists_lt u'
  have ab := (lt_strictMono.lt_iff_lt ha hb).1 hss
  have e1 : lineArc F a = lineArc K c := by rw [lineArc_mid ha, lineArc_mid hc, hu]
  have e2 : lineArc F b = lineArc K d := by rw [lineArc_mid hb, lineArc_mid hd, hu']
  refine ⟨_, a, b, c, d, ⟨ha.1.le, ab, hb.2.le, hc.1.le, contact_lt T.pF T.pK T.below ⟨ha.1.le, ha.2.le⟩ ⟨hc.1.le, hc.2.le⟩ ⟨hb.1.le, hb.2.le⟩
    ⟨hd.1.le, hd.2.le⟩ e1 e2 ab, hd.2.le, e1, e2, fun x hx y hy he => ?_⟩, ha, hb, rfl, rfl, rfl⟩
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hy1 : y ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hy (he ▸ lineArc_mem hx1)
  rw [lineArc_mid hx1, lineArc_mid hy1] at he
  exact h3 (lt x) ⟨lt_strictMono ha hx1 hx.1, lt_strictMono hx1 hb hx.2⟩ ⟨_, (pk_injective he).symm⟩

/-- What is needed of a room. -/
structure RoomFacts (F K : ℝ → ℂ) (ρ s s' : ℝ) (W : Set ℂ) : Prop where
  pos : 0 ≤ s
  lt : s < s'
  fst : F s ∈ range K
  snd : F s' ∈ range K
  free : ∀ t ∈ Ioo s s', F t ∉ range K
  sub : W ⊆ Gap F K
  pre : IsPreconnected W
  ne : W.Nonempty
  max : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Gap F K → (V ∩ W).Nonempty → V ⊆ W
  left : ∀ z ∈ W, z.re ≤ ρ
  contact : ∀ t, F t ∈ closure W → F t ∈ range K → t = s ∨ t = s'
  jordan : ∃ Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧ F s ∈ Γ ∧ F s' ∈ Γ ∧
    ∃ z₀ ∈ Γᶜ, connectedComponentIn Γᶜ z₀ = W ∧ IsBounded W

theorem room_facts {W : Set ℂ} (h : Room F K s s' W) : RoomFacts F K ρ s s' W := by
  obtain ⟨a, b, c, d, C, ha, hb, rfl, rfl, rfl⟩ := h
  have hJ := C.jordan T.pF T.pK
  obtain ⟨hc, hc'⟩ := T.cell_c C
  obtain ⟨hd, hd'⟩ := cell_d C hb
  have hin : jordanIn (loop F K a b c d) ⊆ Diam := C.inside_Diam
  obtain ⟨w₀, hw₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hz₀ : unpk w₀ ∈ pk ⁻¹' jordanIn (loop F K a b c d) := by rw [mem_preimage, pk_unpk (hin hw₀)]; exact hw₀
  have hcomp := C.comp_eq T.pF T.pK T.below hz₀
  have hsub : pk ⁻¹' jordanIn (loop F K a b c d) ⊆ Gap F K := by rw [← hcomp]; exact connectedComponentIn_subset _ _
  have hdiam : loop F K a b c d ⊆ Diam := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact lineArc_mem ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    · exact lineArc_mem ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
  refine ⟨(T.cell_start C).2, lt_strictMono ha hb C.slt, ⟨_, hc'.symm⟩, ⟨_, hd'.symm⟩, fun t ht => cell_free C ha ht.1 fun _ => ht.2, hsub,
    hcomp ▸ isPreconnected_connectedComponentIn, ⟨_, hz₀⟩, fun V hV hVG ⟨w, hw, hw'⟩ => ?_, T.cell_left C hb, fun t h1 h2 => ?_, ?_⟩
  · rw [← hcomp] at hw' ⊢
    rw [connectedComponentIn_eq hw']; exact hV.subset_connectedComponentIn hw hVG
  · exact (cell_contact T.pF T.pK T.below C h1 h2).imp And.right And.right
  · -- the boundary, read in the plane
    have ab := lt_strictMono ha hb C.slt
    have cd := lt_strictMono hc hd C.tlt
    have A1 := isArcFrom_sub ab T.pF.cont.continuousOn T.pF.inj.injOn
    have A2 := isArcFrom_sub cd T.pK.cont.continuousOn T.pK.inj.injOn
    rw [← hc', ← hd'] at A2
    have hΓ := isJordanCurve_arc_union A1 A2 (by
      rw [sub_image ab.le, sub_image cd.le]
      rintro w ⟨⟨t, ht, rfl⟩, ⟨u, hu, he⟩⟩
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inl (by rw [← h])
      rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h']; rfl)
      · exact absurd ⟨u, he⟩ (cell_free C ha h fun _ => h'))
    rw [sub_image ab.le, sub_image cd.le] at hΓ
    have arcEq : ∀ {k : ℝ → ℂ} {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → ∀ z, pk z ∈ lineArc k '' Icc x y ↔ z ∈ k '' Icc (lt x) (lt y) := by
      intro k x y hx hy z
      constructor
      · rintro ⟨t, ht, he⟩
        have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
        rw [lineArc_mid ht1] at he
        exact ⟨lt t, ⟨lt_strictMono.monotoneOn hx ht1 ht.1, lt_strictMono.monotoneOn ht1 hy ht.2⟩, pk_injective he⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt t
        exact ⟨u, ⟨(lt_strictMono.le_iff_le hx hu).1 ht.1, (lt_strictMono.le_iff_le hu hy).1 ht.2⟩, lineArc_mid hu⟩
    have hΓ' : ∀ z, z ∈ F '' Icc (lt a) (lt b) ∪ K '' Icc (lt c) (lt d) ↔ pk z ∈ loop F K a b c d := fun z =>
      or_congr (arcEq ha hb z).symm (arcEq hc hd z).symm
    have h0 : unpk w₀ ∈ (F '' Icc (lt a) (lt b) ∪ K '' Icc (lt c) (lt d))ᶜ := fun h => hz₀.1 ((hΓ' _).1 h)
    refine ⟨_, hΓ, Or.inl ⟨_, ⟨le_rfl, ab.le⟩, rfl⟩, Or.inl ⟨_, ⟨ab.le, le_rfl⟩, rfl⟩, unpk w₀, h0, ?_, ?_⟩
    · refine Subset.antisymm (fun z hz => ?_) ?_
      · refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (image_preconnected isPreconnected_connectedComponentIn)
          (Set.disjoint_left.2 ?_) ⟨pk (unpk w₀), ⟨_, mem_connectedComponentIn h0, rfl⟩, hz₀⟩ ⟨z, hz, rfl⟩
        rintro _ ⟨x, hx, rfl⟩ h
        exact connectedComponentIn_subset _ _ hx ((hΓ' _).2 h)
      · exact IsPreconnected.subset_connectedComponentIn (hcomp ▸ isPreconnected_connectedComponentIn) hz₀
          fun z hz h => hz.1 ((hΓ' _).1 h)
    · have hcl : IsCompact (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
        rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
      refine (hcl.image_of_continuousOn (continuousOn_unpk.mono (union_subset hin hdiam))).isBounded.subset fun z hz => ?_
      exact ⟨pk z, Or.inl hz, unpk_pk z⟩

omit T in
theorem room_eq (hK : ProperLine K) {W W' : Set ℂ} (h : Room F K s s' W) (h' : Room F K s s' W') : W = W' := by
  obtain ⟨a, b, c, d, C, ha, hb, e1, e2, rfl⟩ := h
  obtain ⟨a', b', c', d', C', ha', hb', e1', e2', rfl⟩ := h'
  obtain rfl := lt_strictMono.injOn ha ha' (e1.trans e1'.symm)
  obtain rfl := lt_strictMono.injOn hb hb' (e2.trans e2'.symm)
  obtain rfl := lineArc_injOn hK C.t0I C'.t0I (C.opening.symm.trans C'.opening)
  obtain rfl := lineArc_injOn hK C.t1I C'.t1I (C.closing.symm.trans C'.closing)
  rfl

end Two

end IGBlueprint.Lib.N79_1RulPas
