import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N40_3FinWall
import MoT.S08DDef
import MoT.S08CB
import MoT.S08CDef

/-!
# Piece 8d, part A: cells between consecutive contacts

`L` is a proper line below its translate. `exists_cell_of`: two consecutive contacts bound a cell of the library (`N29_5Fin.Cell`).
`inside_eq`: its inside is, in the logarithmic plane, the inside of `wallLoop`.
-/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint IGBlueprint.Lib Topology
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)
open scoped Real

namespace MoT.S08D
open MoT.S08C
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

theorem deck_one (z : ℂ) : IGBlueprint.deck 1 z = z + 2 * π * Complex.I := by
  simp only [IGBlueprint.deck, fullTurn]; push_cast; ring

theorem mem_contact {L : ℝ → ℂ} {x : ℝ × ℝ} : x ∈ contactPairs L ↔ L x.1 = (IGBlueprint.deck 1 ∘ L) x.2 := by
  rw [Function.comp_apply, deck_one]; rfl

theorem wallLoop_eq (L : ℝ → ℂ) (x y : ℝ × ℝ) :
    wallLoop L x y = L '' Icc x.1 y.1 ∪ (IGBlueprint.deck 1 ∘ L) '' Icc x.2 y.2 := by
  unfold wallLoop
  congr 2
  funext u
  rw [Function.comp_apply, deck_one]

/-- The cell of the library with the times of `x` and `y`. -/
structure CellAt (L : ℝ → ℂ) (x y : ℝ × ℝ) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  cell : Cell L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁
  s0 : s₀ ∈ Ioo (0 : ℝ) 1
  s1 : s₁ ∈ Ioo (0 : ℝ) 1
  t0 : t₀ ∈ Ioo (0 : ℝ) 1
  t1 : t₁ ∈ Ioo (0 : ℝ) 1
  es0 : lt s₀ = x.1
  es1 : lt s₁ = y.1
  et0 : lt t₀ = x.2
  et1 : lt t₁ = y.2

variable {L : ℝ → ℂ} {x y : ℝ × ℝ} {s₀ s₁ t₀ t₁ : ℝ}

/-- A meeting of the packed lines at an inner time is a contact. -/
theorem contact_of_arc {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : lineArc L s = lineArc (IGBlueprint.deck 1 ∘ L) t) : t ∈ Ioo (0 : ℝ) 1 ∧ (lt s, lt t) ∈ contactPairs L := by
  have h1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (h ▸ lineArc_mem hs)
  rw [lineArc_mid hs, lineArc_mid h1] at h
  exact ⟨h1, mem_contact.2 (pk_injective h)⟩

theorem contact_of_arc' {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : lineArc L s = lineArc (IGBlueprint.deck 1 ∘ L) t) : s ∈ Ioo (0 : ℝ) 1 :=
  mem_Ioo_of_Diam hs (h ▸ lineArc_mem ht)

section Line
variable (hL : ProperLine L) (hB : Below L (IGBlueprint.deck 1 ∘ L))
include hL hB

/-- **Two consecutive contacts bound a cell.** -/
theorem exists_cell_of (hx : x ∈ contactPairs L) (hy : y ∈ contactPairs L) (hxy : x.1 < y.1)
    (hfree : ∀ z ∈ contactPairs L, z.1 ∉ Ioo x.1 y.1) : ∃ s₀ s₁ t₀ t₁, CellAt L x y s₀ s₁ t₀ t₁ := by
  have hxy' : x.2 < y.2 := (mono hL hB (mem_contact.1 hx) (mem_contact.1 hy)).1 hxy
  obtain ⟨s₀, a0, a0'⟩ := N29_5Fin.exists_lt x.1
  obtain ⟨s₁, a1, a1'⟩ := N29_5Fin.exists_lt y.1
  obtain ⟨t₀, b0, b0'⟩ := N29_5Fin.exists_lt x.2
  obtain ⟨t₁, b1, b1'⟩ := N29_5Fin.exists_lt y.2
  refine ⟨s₀, s₁, t₀, t₁, ⟨⟨a0.1.le, ?_, a1.2.le, b0.1.le, ?_, b1.2.le, ?_, ?_, ?_⟩, a0, a1, b0, b1, a0', a1', b0', b1'⟩⟩
  · rw [← lt_strictMono.lt_iff_lt a0 a1, a0', a1']; exact hxy
  · rw [← lt_strictMono.lt_iff_lt b0 b1, b0', b1']; exact hxy'
  · rw [lineArc_mid a0, lineArc_mid b0, a0', b0', mem_contact.1 hx]
  · rw [lineArc_mid a1, lineArc_mid b1, a1', b1', mem_contact.1 hy]
  · intro s hs t ht he
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨a0.1.trans hs.1, hs.2.trans a1.2⟩
    refine hfree _ (contact_of_arc hsI ht he).2 ⟨?_, ?_⟩
    · rw [← a0']; exact lt_strictMono a0 hsI hs.1
    · rw [← a1']; exact lt_strictMono hsI a1 hs.2

omit hL hB in
theorem CellAt.loop_eq (c : CellAt L x y s₀ s₁ t₀ t₁) :
    loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁ = pk '' wallLoop L x y := by
  rw [wallLoop_eq, image_union, loop, lineArc_image_Icc c.s0 c.s1 c.cell.slt.le, lineArc_image_Icc c.t0 c.t1 c.cell.tlt.le,
    c.es0, c.es1, c.et0, c.et1]

omit hB in
theorem CellAt.jordan (c : CellAt L x y s₀ s₁ t₀ t₁) : IsJordanCurve (wallLoop L x y) := by
  have h1 := c.cell.jordan hL (N29_2.properLine_deck hL 1)
  have hD : loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁ ⊆ Diam := by rw [c.loop_eq]; exact image_subset_Diam _
  have h2 := InteractingSLE.Foundations.Schoenflies.isJordanCurve_image h1 (continuousOn_unpk.mono hD) fun p hp q hq h => by
    rw [← pk_unpk (hD hp), h, pk_unpk (hD hq)]
  have h3 : unpk '' loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁ = wallLoop L x y := by
    rw [c.loop_eq, image_image]; simp only [unpk_pk, image_id']
  rwa [h3] at h2

omit hB in
/-- **The inside of the loop in the logarithmic plane is the inside of the cell.** -/
theorem CellAt.inside_eq (c : CellAt L x y s₀ s₁ t₀ t₁) :
    pk ⁻¹' jordanIn (loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁) = jordanIn (wallLoop L x y) := by
  have hJ := c.jordan hL
  have hJ' := c.cell.jordan hL (N29_2.properLine_deck hL 1)
  have hin : jordanIn (loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁) ⊆ Diam := c.cell.inside_Diam
  set Γ := loop L (IGBlueprint.deck 1 ∘ L) s₀ s₁ t₀ t₁ with hΓ
  have hΓe : Γ = pk '' wallLoop L x y := c.loop_eq
  have hcD : closure (jordanIn Γ) ⊆ Diam := by
    rw [InteractingSLE.WangWu.closure_jordanIn hJ']
    exact union_subset hin (by rw [hΓe]; exact image_subset_Diam _)
  set D := pk ⁻¹' jordanIn Γ with hD
  have hDe : D = unpk '' jordanIn Γ := by
    ext z
    exact ⟨fun hz => ⟨pk z, hz, unpk_pk z⟩, by rintro ⟨w, hw, rfl⟩; show pk (unpk w) ∈ jordanIn Γ; rwa [pk_unpk (hin hw)]⟩
  have hoff : ∀ z ∈ D, z ∉ wallLoop L x y := fun z hz hzJ => hz.1 (by rw [hΓe]; exact mem_image_of_mem _ hzJ)
  have hDb : Bornology.IsBounded D := by
    have h1 : IsCompact (closure (jordanIn Γ)) := (InteractingSLE.WangWu.isBounded_jordanIn hJ').isCompact_closure
    exact (h1.image_of_continuousOn (continuousOn_unpk.mono hcD)).isBounded.subset (hDe ▸ image_mono subset_closure)
  have hDo : IsOpen D := (InteractingSLE.WangWu.isOpen_jordanIn hJ').preimage continuous_pk
  have hfr : frontier D ⊆ wallLoop L x y := by
    intro z hz
    rw [hDo.frontier_eq] at hz
    have h1 : pk z ∈ closure (jordanIn Γ) := map_mem_closure continuous_pk hz.1 fun w hw => hw
    rw [InteractingSLE.WangWu.closure_jordanIn hJ'] at h1
    have h2 := h1.resolve_left hz.2
    rw [hΓe] at h2
    exact pk_injective.mem_set_image.1 h2
  have h1 : D ⊆ jordanIn (wallLoop L x y) := fun z hz => ⟨hoff z hz, hDb.subset
    (N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨z, mem_connectedComponentIn (hoff z hz), hz⟩
      (disjoint_left.2 fun w hw hwf => connectedComponentIn_subset _ _ hw (hfr hwf)))⟩
  have hne : D.Nonempty := by
    have h2 : (closure (jordanIn Γ)).Nonempty :=
      ⟨_, InteractingSLE.WangWu.mem_closure_jordanIn hJ' (c.cell.open_mem)⟩
    rw [hDe]; exact (closure_nonempty_iff.1 h2).image _
  obtain ⟨z, hz⟩ := hne
  exact Subset.antisymm h1 (N29_8Lens.sub_of_frontier (InteractingSLE.WangWu.isPreconnected_jordanIn hJ) ⟨z, h1 hz, hz⟩
    (disjoint_left.2 fun w hw hwf => hw.1 (hfr hwf)))

/-- The inside is a component of the open region between the line and its translate. -/
theorem CellAt.comp (c : CellAt L x y s₀ s₁ t₀ t₁) :
    IsComp (Gap L (IGBlueprint.deck 1 ∘ L)) (jordanIn (wallLoop L x y)) := by
  have hg := N29_2.properLine_deck hL 1
  have hne : (jordanIn (wallLoop L x y)).Nonempty := by
    have h2 : (closure (jordanIn (wallLoop L x y))).Nonempty := ⟨L x.1, InteractingSLE.WangWu.mem_closure_jordanIn (c.jordan hL)
      (Or.inl ⟨x.1, left_mem_Icc.2 (by rw [← c.es0, ← c.es1]; exact (lt_strictMono c.s0 c.s1 c.cell.slt).le), rfl⟩)⟩
    exact closure_nonempty_iff.1 h2
  obtain ⟨z, hz⟩ := hne
  rw [← c.inside_eq hL] at hz ⊢
  exact ⟨z, pk_image_iff.1 (c.cell.inside_gap hL hg hB hz), (c.cell.comp_eq hL hg hB hz).symm⟩

theorem CellAt.injOn (c : CellAt L x y s₀ s₁ t₀ t₁) : InjOn Complex.exp (jordanIn (wallLoop L x y)) := by
  obtain ⟨z, -, he⟩ := c.comp hL hB
  rw [he]; exact (bijOn_gap hL hB).injOn.mono (connectedComponentIn_subset _ _)

theorem CellAt.exp_comp (c : CellAt L x y s₀ s₁ t₀ t₁) :
    IsComp (Slit L) (Complex.exp '' jordanIn (wallLoop L x y)) := N29_5Fin.exp_comp hL hB (c.comp hL hB)

/-- Two cells with the same image have the same times. -/
theorem CellAt.unique (c : CellAt L x y s₀ s₁ t₀ t₁) {x' y' : ℝ × ℝ} {s₀' s₁' t₀' t₁' : ℝ} (c' : CellAt L x' y' s₀' s₁' t₀' t₁')
    (he : Complex.exp '' jordanIn (wallLoop L x y) = Complex.exp '' jordanIn (wallLoop L x' y')) : x = x' ∧ y = y' := by
  obtain ⟨z, hz, h1⟩ := c.comp hL hB
  obtain ⟨z', -, h1'⟩ := c'.comp hL hB
  have h2 : jordanIn (wallLoop L x y) = jordanIn (wallLoop L x' y') :=
    ((bijOn_gap hL hB).injOn.image_eq_image_iff (h1 ▸ connectedComponentIn_subset _ _) (h1' ▸ connectedComponentIn_subset _ _)).1 he
  have h3 : z ∈ jordanIn (wallLoop L x y) := h1 ▸ mem_connectedComponentIn hz
  have h4 := h2 ▸ h3
  rw [← c.inside_eq hL] at h3
  rw [← c'.inside_eq hL] at h4
  obtain ⟨e1, e2, e3, e4⟩ := N37_4Fin.cell_eq hL (N29_2.properLine_deck hL 1) hB c.cell c'.cell h3 h4
  exact ⟨Prod.ext (by rw [← c.es0, ← c'.es0, e1]) (by rw [← c.et0, ← c'.et0, e3]),
    Prod.ext (by rw [← c.es1, ← c'.es1, e2]) (by rw [← c.et1, ← c'.et1, e4])⟩

/-- If the contacts are unbounded towards both ends, each component comes from two consecutive contacts. -/
theorem exists_cellAt (h1 : ∀ m, ∃ z ∈ contactPairs L, z.1 < m) (h2 : ∀ m, ∃ z ∈ contactPairs L, m < z.1) {U : Set ℂ}
    (hU : IsComp (Slit L) U) : ∃ x ∈ contactPairs L, ∃ y ∈ contactPairs L, ∃ s₀ s₁ t₀ t₁, CellAt L x y s₀ s₁ t₀ t₁ ∧
      (∀ z ∈ contactPairs L, z.1 ∉ Ioo x.1 y.1) ∧ Complex.exp '' jordanIn (wallLoop L x y) = U := by
  have hg := N29_2.properLine_deck hL 1
  obtain ⟨w, hw, rfl⟩ := hU
  obtain ⟨z, hz, rfl⟩ := (bijOn_gap hL hB).surjOn hw
  obtain ⟨s₀, s₁, t₀, t₁, c, hin, -⟩ := N29_5Fin.exists_cell hL hg hB hz
  -- a contact at a time in the cell is impossible
  have key : ∀ q ∈ contactPairs L, ∀ s ∈ Ioo s₀ s₁, s ∈ Ioo (0 : ℝ) 1 → lt s ≠ q.1 := by
    intro q hq s hs hsI he
    obtain ⟨t, ht, hte⟩ := N29_5Fin.exists_lt q.2
    exact c.free s hs t (Ioo_subset_Icc_self ht) (by rw [lineArc_mid hsI, lineArc_mid ht, he, hte, mem_contact.1 hq])
  have a0 : 0 < s₀ := by
    refine c.s0.lt_of_ne fun h0 => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_between c.slt
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨h0 ▸ hm1, hm2.trans_le c.s1⟩
    obtain ⟨q, hq, hqm⟩ := h1 (lt m)
    obtain ⟨s, hs, he⟩ := N29_5Fin.exists_lt q.1
    exact key q hq s ⟨h0 ▸ hs.1, ((lt_strictMono.lt_iff_lt hs hmI).1 (he ▸ hqm)).trans hm2⟩ hs he
  have a1 : s₁ < 1 := by
    refine c.s1.lt_of_ne fun h0 => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_between c.slt
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨c.s0.trans_lt hm1, h0 ▸ hm2⟩
    obtain ⟨q, hq, hqm⟩ := h2 (lt m)
    obtain ⟨s, hs, he⟩ := N29_5Fin.exists_lt q.1
    exact key q hq s ⟨hm1.trans ((lt_strictMono.lt_iff_lt hmI hs).1 (he ▸ hqm)), h0 ▸ hs.2⟩ hs he
  have b0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨a0, c.slt.trans a1⟩
  have b1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨a0.trans c.slt, a1⟩
  obtain ⟨d0, hx⟩ := contact_of_arc b0 c.t0I c.opening
  obtain ⟨d1, hy⟩ := contact_of_arc b1 c.t1I c.closing
  have C : CellAt L (lt s₀, lt t₀) (lt s₁, lt t₁) s₀ s₁ t₀ t₁ := ⟨c, b0, b1, d0, d1, rfl, rfl, rfl, rfl⟩
  refine ⟨_, hx, _, hy, s₀, s₁, t₀, t₁, C, fun q hq hq' => ?_, ?_⟩
  · obtain ⟨s, hs, he⟩ := N29_5Fin.exists_lt q.1
    rw [← he] at hq'
    exact key q hq s ⟨(lt_strictMono.lt_iff_lt b0 hs).1 hq'.1, (lt_strictMono.lt_iff_lt hs b1).1 hq'.2⟩ hs he
  · rw [← C.inside_eq hL, ← c.comp_eq hL hg hB hin]
    exact image_component Complex.continuous_exp Complex.isOpenMap_exp (isOpen_Gap hL hg) (bijOn_gap hL hB) hz

/-- **Without contacts there is one component.** -/
theorem connected_of_empty (h : contactPairs L = ∅) : IsConnected (Slit L) := by
  have hg := N29_2.properLine_deck hL 1
  have hno : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, lineArc L s ≠ lineArc (IGBlueprint.deck 1 ∘ L) t := fun s hs t ht he => by
    have := (contact_of_arc hs ht he).2
    rw [h] at this; exact this
  have c : Cell L (IGBlueprint.deck 1 ∘ L) 0 1 0 1 := ⟨le_rfl, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl,
    by rw [lineArc_zero, lineArc_zero], by rw [lineArc_one, lineArc_one], hno⟩
  have hall : ∀ z ∈ Gap L (IGBlueprint.deck 1 ∘ L), pk z ∈ jordanIn (loop L (IGBlueprint.deck 1 ∘ L) 0 1 0 1) := by
    intro z hz
    obtain ⟨s₀, s₁, t₀, t₁, c', hin, -⟩ := N29_5Fin.exists_cell hL hg hB hz
    obtain ⟨e1, e2, e3, e4⟩ := c.eq_of_overlap hg c' (c'.slt.trans_le c'.s1) (c'.s0.trans_lt c'.slt)
    rw [← e1, ← e2, ← e3, ← e4] at hin
    exact hin
  have hne : (jordanIn (loop L (IGBlueprint.deck 1 ∘ L) 0 1 0 1)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, InteractingSLE.WangWu.mem_closure_jordanIn (c.jordan hL hg) c.open_mem⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, hz, rfl⟩ := c.inside_gap hL hg hB hw
  have he : Gap L (IGBlueprint.deck 1 ∘ L) = connectedComponentIn (Gap L (IGBlueprint.deck 1 ∘ L)) z :=
    Subset.antisymm (fun v hv => by rw [c.comp_eq hL hg hB hw]; exact hall v hv) (connectedComponentIn_subset _ _)
  rw [← (bijOn_gap hL hB).image_eq]
  refine IsConnected.image ⟨⟨z, hz⟩, ?_⟩ _ Complex.continuous_exp.continuousOn
  rw [he]; exact isPreconnected_connectedComponentIn

end Line

end MoT.S08D
