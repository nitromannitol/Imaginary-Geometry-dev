import IGBlueprint.Lib.N48_6FinWrd

/-!
# Node 46.3: the one lens of the strip for `8 ≤ K`

For `8 ≤ K` the two walls have no common point and the strip is connected. So each occupied lens has its ends at the two ends of the
strip (`ends_full`), its domain is the whole strip (`dom_full`), and the trace of its chord is the closed strip (`high_trace`).
`frontier_adm`: the boundary of the closed strip in the sphere consists of the two packed lines. `sector_shf`: the closed strip on the
other sheets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str Shf Cof line_iff deck_reE)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one lineArc_mid lineArc_mem lineArc_continuousOn Adm Diam pk pk_mem range_pk pk_mem_Adm pk_injective packed_trace mem_closure_upSet mem_closure_downSet continuous_pk Icc_cases neg_one_mem_Adm one_mem_Adm Below arc_mem_Adm range_notMem_sides mem_range_of_notMem mem_Ioo_of_Diam isOpenMap_pk Diam_subset_ball lineArc_range)
open IGBlueprint.Lib.N36_2Fin (dk dk_vertex dk_pk)
open IGBlueprint.Lib.N42_4Fin (gchord ChordOK gap_trace expPacked_cont isCompact_adm)

variable {K : ℝ} {p : Seed} {l : Lens} {a c : Passage} {g : PlaneField} {m : ℤ} {d d' : Walls} {f k : ℝ → ℂ}

/-- A common point of the packed lines is an end when the lines are disjoint. -/
theorem end_of_meet (hZ : range f ∩ range k = ∅) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : lineArc f s = lineArc k t) :
    s = 0 ∨ s = 1 := by
  rcases Icc_cases hs with h | h | h
  · exact .inl h
  · exact .inr h
  · exfalso
    have h1 : lineArc k t ∈ Diam := e ▸ lineArc_mem h
    have h2 := mem_Ioo_of_Diam ht h1
    rw [lineArc_mid h, lineArc_mid h2] at e
    have h3 := pk_injective e
    have h4 : f (N29_5Fin.lt s) ∈ range f ∩ range k := ⟨⟨_, rfl⟩, h3 ▸ ⟨_, rfl⟩⟩
    rw [hZ] at h4
    exact h4

/-- **The ends of the lens.** -/
theorem ends_full (H : Str a c) (hZ : range a.pos ∩ range c.pos = ∅) (hl : l.incident a c) : l.entry = pt (-1) ∧ l.exit = pt 1 := by
  obtain ⟨s₀, s₁, t₀, t₁, h⟩ := H.cof hl
  have C := h.cell
  have h0 := end_of_meet hZ ⟨C.s0, C.slt.le.trans C.s1⟩ ⟨C.t0, C.tlt.le.trans C.t1⟩ C.opening
  have h1 := end_of_meet hZ ⟨C.s0.trans C.slt.le, C.s1⟩ ⟨C.t0.trans C.tlt.le, C.t1⟩ C.closing
  have e0 : s₀ = 0 := h0.resolve_right fun h => by linarith [C.slt, C.s1]
  have e1 : s₁ = 1 := h1.resolve_left fun h => by linarith [C.slt, C.s0]
  rw [h.en, h.ex, e0, e1, lineArc_zero, lineArc_one]
  exact ⟨rfl, rfl⟩

/-- **The domain of the lens.** -/
theorem dom_full (hG : IsConnected (a.gapRegion c)) (hl : l.incident a c) : points l.dom = a.gapRegion c := by
  obtain ⟨z, hz, h⟩ := hl.2.1
  rw [h, hG.isPreconnected.connectedComponentIn hz]

/-! ### The closed strip -/

/-- The packed closed region between two lines. -/
theorem packed_adm (ha : ProperLine a.pos) (hc : ProperLine c.pos) :
    insert (pt (-1)) (insert (pt 1) (packed '' (closure a.above ∩ closure c.below))) = pt '' Adm a.pos c.pos := by
  have h1 : ∀ z, z ∈ closure a.above ∩ closure c.below ↔ z ∉ downSet a.pos ∧ z ∉ upSet c.pos := fun z =>
    and_congr (mem_closure_upSet ha) (mem_closure_downSet hc)
  refine Subset.antisymm ?_ ?_
  · rintro _ (rfl | rfl | ⟨z, hz, rfl⟩)
    · exact ⟨-1, neg_one_mem_Adm, rfl⟩
    · exact ⟨1, one_mem_Adm, rfl⟩
    · exact ⟨pk z, pk_mem_Adm ((h1 z).1 hz).2 ((h1 z).1 hz).1, rfl⟩
  · rintro _ ⟨w, ⟨hw | rfl | rfl, h2, h3⟩, rfl⟩
    · obtain ⟨z, rfl⟩ : w ∈ range pk := by rw [range_pk]; exact hw
      exact Or.inr (Or.inr ⟨z, (h1 z).2 ⟨fun h => h3 ⟨z, h, rfl⟩, fun h => h2 ⟨z, h, rfl⟩⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- For disjoint lines the closed region is the closure of the open one. -/
theorem closed_sub (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hZ : range a.pos ∩ range c.pos = ∅) :
    closure a.above ∩ closure c.below ⊆ closure (a.gapRegion c) := by
  intro z hz
  have a1 : z ∉ downSet a.pos := (mem_closure_upSet ha).1 hz.1
  have a2 : z ∉ upSet c.pos := (mem_closure_downSet hc).1 hz.2
  by_cases h1 : z ∈ upSet a.pos
  · exact ha.sides.1.inter_closure ⟨h1, hz.2⟩
  · have h2 := mem_range_of_notMem ha h1 a1
    have h3 : z ∈ downSet c.pos := by
      by_contra h3
      have h4 : z ∈ range a.pos ∩ range c.pos := ⟨h2, mem_range_of_notMem hc a2 h3⟩
      rw [hZ] at h4
      exact h4
    exact hc.sides.2.1.closure_inter ⟨hz.1, h3⟩

theorem pack_cont : Continuous packed := OnePoint.continuous_coe.comp continuous_pk

/-- **The trace of the full chord.** -/
theorem full_trace (H : Str a c) (hZ : range a.pos ∩ range c.pos = ∅) (hG : IsConnected (a.gapRegion c)) (hl : l.incident a c)
    (hK : 8 ≤ K) (hq : ChordOK K (gchord K (l.field p 0 g))) : (l.gapChord K p g).trace = pt '' Adm a.pos c.pos := by
  have hv := hl.1
  have h1 : (gchord K (l.field p 0 g)).trace = closure half := by
    refine hq.half.antisymm (closure_minimal ?_ (N37_3.isCompact_trace _).isClosed)
    rintro _ ⟨w, hw, rfl⟩
    exact hq.full hK w hw
  rw [gap_trace hv hq.half, h1, hv.2.2.2.1.image_eq, ← packed_adm H.la H.lc]
  have hr : l.room = packed '' a.gapRegion c := by rw [← dom_full hG hl]; rfl
  obtain ⟨e0, e1⟩ := ends_full H hZ hl
  refine Subset.antisymm ?_ ?_
  · rw [packed_adm H.la H.lc]
    refine closure_minimal ?_ ((isCompact_adm H.la H.lc).image OnePoint.continuous_coe).isClosed
    rw [hr, ← packed_adm H.la H.lc]
    exact fun x ⟨z, hz, e⟩ => .inr (.inr ⟨z, ⟨subset_closure hz.1, subset_closure hz.2⟩, e⟩)
  · rintro _ (rfl | rfl | ⟨z, hz, rfl⟩)
    · rw [← e0]
      exact hv.2.2.2.1.mapsTo (by simpa [realPt] using N9_8.realPt_mem_closure_half 0)
    · rw [← e1]
      exact hv.2.2.2.1.mapsTo (N1_2.onAxis_mem_closure_half N1_2.onAxis_pole)
    · rw [hr]
      exact image_closure_subset_closure_image pack_cont (mem_image_of_mem _ (closed_sub H.la H.lc hZ hz))

/-! ### The boundary of the closed strip -/

/-- **The boundary of the closed strip.** -/
theorem frontier_adm (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hB : Below a.pos c.pos) :
    frontier (pt '' Adm a.pos c.pos) = a.packedLine.trace ∪ c.packedLine.trace := by
  have hcp := isCompact_adm ha hc
  have hD : ∀ {w : ℂ}, ‖w‖ = 1 → w ∉ interior (Adm a.pos c.pos) := fun {w} hw h => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior w h
    have h1 : (((1 + ε/2 : ℝ) : ℂ) * w) ∈ Adm a.pos c.pos := interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε/2 : ℝ) : ℂ) * w - w = ((ε/2 : ℝ) : ℂ) * w by push_cast; ring, norm_mul, hw, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith))
    have h2 : ‖((1 + ε/2 : ℝ) : ℂ) * w‖ = 1 + ε/2 := by rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rcases h1.1 with h3 | h3 | h3
    · have := mem_ball_zero_iff.1 (Diam_subset_ball h3)
      linarith
    · rw [h3, norm_one] at h2; linarith
    · rw [h3, norm_neg, norm_one] at h2; linarith
  have key : frontier (Adm a.pos c.pos) = lineArc a.pos '' Icc 0 1 ∪ lineArc c.pos '' Icc 0 1 := by
    rw [hcp.isClosed.frontier_eq]
    ext w
    constructor
    · rintro ⟨hw, hi⟩
      rcases hw.1 with h | rfl | rfl
      · obtain ⟨z, rfl⟩ : w ∈ range pk := by rw [range_pk]; exact h
        have b1 : z ∉ upSet c.pos := fun h => hw.2.1 ⟨z, h, rfl⟩
        have b2 : z ∉ downSet a.pos := fun h => hw.2.2 ⟨z, h, rfl⟩
        by_cases b3 : z ∈ upSet a.pos
        · by_cases b4 : z ∈ downSet c.pos
          · refine absurd (interior_maximal ?_ (isOpenMap_pk _ (ha.sides.1.inter hc.sides.2.1)) ⟨z, ⟨b3, b4⟩, rfl⟩) hi
            rintro _ ⟨y, ⟨y1, y2⟩, rfl⟩
            exact pk_mem_Adm (fun h => Set.disjoint_left.1 hc.sides.2.2.1 h y2) fun h => Set.disjoint_left.1 ha.sides.2.2.1 y1 h
          · right
            have h2 : pk z ∈ lineArc c.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ (mem_range_of_notMem hc b1 b4)
            exact image_mono Ioo_subset_Icc_self h2
        · left
          have h2 : pk z ∈ lineArc a.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ (mem_range_of_notMem ha b3 b2)
          exact image_mono Ioo_subset_Icc_self h2
      · exact .inl ⟨1, ⟨zero_le_one, le_rfl⟩, lineArc_one⟩
      · exact .inl ⟨0, ⟨le_rfl, zero_le_one⟩, lineArc_zero⟩
    · have hN : ∀ {S : Set ℂ} {z : ℂ}, z ∈ closure S → (∀ y ∈ S, pk y ∉ Adm a.pos c.pos) → pk z ∉ interior (Adm a.pos c.pos) := by
        intro S z hz hS h
        have h1 := image_closure_subset_closure_image continuous_pk (mem_image_of_mem pk hz)
        obtain ⟨_, h2, y, hy, rfl⟩ := mem_closure_iff.1 h1 _ isOpen_interior h
        exact hS y hy (interior_subset h2)
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨arc_mem_Adm ha (Below.refl _) hB ht, ?_⟩
        rcases Icc_cases ht with rfl | rfl | h
        · rw [lineArc_zero]; exact hD (by rw [norm_neg, norm_one])
        · rw [lineArc_one]; exact hD norm_one
        · rw [lineArc_mid h]
          exact hN ((mem_closure_downSet ha).2 (range_notMem_sides ha _).1) fun y hy h' => h'.2.2 ⟨y, hy, rfl⟩
      · refine ⟨arc_mem_Adm hc hB (Below.refl _) ht, ?_⟩
        rcases Icc_cases ht with rfl | rfl | h
        · rw [lineArc_zero]; exact hD (by rw [norm_neg, norm_one])
        · rw [lineArc_one]; exact hD norm_one
        · rw [lineArc_mid h]
          exact hN ((mem_closure_upSet hc).2 (range_notMem_sides hc _).2) fun y hy h' => h'.2.1 ⟨y, hy, rfl⟩
  have hO : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hC : IsClosed (pt '' Adm a.pos c.pos) := (hcp.image OnePoint.continuous_coe).isClosed
  have e1 : frontier (pt '' Adm a.pos c.pos) = pt '' frontier (Adm a.pos c.pos) := by
    rw [hC.frontier_eq, hcp.isClosed.frontier_eq, image_sdiff hO.injective]
    congr 1
    refine Subset.antisymm (fun x hx => ?_) (interior_maximal (image_mono interior_subset) (hO.isOpenMap _ isOpen_interior))
    obtain ⟨w, -, rfl⟩ := interior_subset hx
    refine ⟨w, mem_interior.2 ⟨pt ⁻¹' interior (pt '' Adm a.pos c.pos), fun y hy => ?_, isOpen_interior.preimage hO.continuous, hx⟩, rfl⟩
    obtain ⟨y', h1, h2⟩ := interior_subset hy
    exact hO.injective h2 ▸ h1
  rw [e1, key, image_union, packed_trace ha, packed_trace hc]

/-! ### The other sheets -/

/-- **The closed strip on another sheet.** -/
theorem adm_shf {a' c' : Passage} (h : Shf m a a') (h' : Shf m c c') (ha : ProperLine a.pos) (hc : ProperLine c.pos) :
    pt '' Adm a'.pos c'.pos = dk m '' (pt '' Adm a.pos c.pos) := by
  rw [← packed_adm (h.line ha) (h'.line hc), ← packed_adm ha hc, image_insert_eq, image_insert_eq, (dk_vertex m).1, (dk_vertex m).2]
  congr 2
  have h1 : ∀ z, deck m z ∈ closure a'.above ∩ closure c'.below ↔ z ∈ closure a.above ∩ closure c.below := fun z =>
    and_congr (((mem_closure_upSet (h.line ha)).trans (not_congr (h.sides ha z).2)).trans (mem_closure_upSet ha).symm)
      (((mem_closure_downSet (h'.line hc)).trans (not_congr (h'.sides hc z).1)).trans (mem_closure_downSet hc).symm)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨deck (-m) z, (h1 _).1 ?_, rfl⟩, ?_⟩
    · rwa [N48_4Fin.deck_neg']
    · show dk m (pt (pk _)) = _
      rw [dk_pk, N48_4Fin.deck_neg']; rfl
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨deck m z, (h1 z).2 hz, ?_⟩
    show pt (pk _) = dk m (pt (pk z))
    rw [dk_pk]

end IGBlueprint.Lib.N46_3Fin
