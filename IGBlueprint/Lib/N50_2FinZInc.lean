import IGBlueprint.Lib.N50_2FinZMov

/-!
# Node 50.2, step `LastStep`: the moved lens and its walls

`Frr.wall_mv`: a wall of the moved lens. `Frr.incident_mv`: the moved lens is incident to two lines which are linked with the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

variable {l : Lens} {δ : ℂ} {r₀ r₁ R : ℝ}

theorem lt_mono_iff {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : lt s < lt t ↔ s < t := lt_strictMono.lt_iff_lt hs ht

/-- An arc in the two parameters. -/
theorem arc_image {f : ℝ → ℂ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    lineArc f '' Ioo s t = (fun u => pk (f u)) '' Ioo (lt s) (lt t) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    exact ⟨lt u, ⟨(lt_mono_iff hs hu').2 hu.1, (lt_mono_iff hu' ht).2 hu.2⟩, (lineArc_mid hu').symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu', rfl⟩ := N29_5Fin.exists_lt v
    exact ⟨u, ⟨(lt_mono_iff hs hu').1 hv.1, (lt_mono_iff hu' ht).1 hv.2⟩, lineArc_mid hu'⟩

/-- **A wall of the moved lens.** -/
theorem Frr.wall_mv (h : Frr l δ) {a a' : Passage} (ha : ProperLine a.pos) (ha' : ProperLine a'.pos) (H : Lk a.pos a'.pos δ r₀ R)
    (hR : ∀ ζ ∈ closure (points l.dom), R ≤ ζ.re) {s : Side} (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    a'.packedLine.precedes (mv l δ).entry (mv l δ).exit ∧
      (a'.packedLine.between (mv l δ).entry (mv l δ).exit).openTrace = bank (mv l δ).chart s := by
  obtain ⟨s₀, s₁, h0, h01, h1, hen, hex, hbk⟩ := wall_times ha (entry_ne_exit h.valid) hp hb
  obtain ⟨k1, v₀, φ, k2, k3⟩ := H
  -- the two ends are finite points
  have fin : ∀ {t : ℝ} {x : Sph}, x ∈ closure half → l.chart x = pt (lineArc a.pos t) → 0 ≤ t → t ≤ 1 →
      ∃ ht : t ∈ Ioo (0 : ℝ) 1, r₀ ≤ lt t ∧ unpack (l.chart x) = a.pos (lt t) := fun {t x} hx e t0 t1 => by
    obtain ⟨w, hw, e1, e2⟩ := h.pt_of hx
    have e3 : lineArc a.pos t = pk w := OnePoint.coe_injective (e.symm.trans e1)
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      rcases Icc_cases ⟨t0, t1⟩ with h | h | h
      · rw [h, lineArc_zero] at e3; exact absurd (e3 ▸ pk_mem w) neg_one_notMem_Diam
      · rw [h, lineArc_one] at e3; exact absurd (e3 ▸ pk_mem w) one_notMem_Diam
      · exact h
    rw [lineArc_mid ht] at e3
    have e4 := pk_injective e3
    refine ⟨ht, le_of_not_gt fun h2 => ?_, e2.trans e4.symm⟩
    have := k1 _ h2.le
    rw [e4] at this
    exact absurd (hR w hw) (not_le.2 this)
  have hz : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have hinf : pole ∈ closure half := N4_5.pole_mem_closure_half
  obtain ⟨m0, i0, u0⟩ := fin hz hen h0 (h01.le.trans h1)
  obtain ⟨m1, i1, u1⟩ := fin hinf hex (h0.trans h01.le) h1
  obtain ⟨t₀, n0, q0⟩ := N29_5Fin.exists_lt (φ ⟨lt s₀, i0⟩ : ℝ)
  obtain ⟨t₁, n1, q1⟩ := N29_5Fin.exists_lt (φ ⟨lt s₁, i1⟩ : ℝ)
  have hlt : t₀ < t₁ := by
    rw [← lt_mono_iff n0 n1, q0, q1]
    exact φ.strictMono (show (⟨lt s₀, i0⟩ : Ici r₀) < ⟨lt s₁, i1⟩ from (lt_mono_iff m0 m1).2 h01)
  have e0 : (mv l δ).entry = pt (lineArc a'.pos t₀) := by
    show packed (lam δ (unpack (l.chart (pt 0)))) = _
    rw [u0, lineArc_mid n0, q0, (k3 ⟨lt s₀, i0⟩).2]; rfl
  have e1 : (mv l δ).exit = pt (lineArc a'.pos t₁) := by
    show packed (lam δ (unpack (l.chart pole))) = _
    rw [u1, lineArc_mid n1, q1, (k3 ⟨lt s₁, i1⟩).2]; rfl
  have c0 := Ioo_subset_Icc_self n0
  have c1 := Ioo_subset_Icc_self n1
  rw [e0, e1]
  refine ⟨(precedes_iff ha' c0 c1).2 hlt.le, ?_⟩
  rw [(between_eq ha' c0 c1 hlt).2, arc_image n0 n1, q0, q1]
  have e2 : bank (mv l δ).chart s = (fun y => packed (lam δ (unpack y))) '' bank l.chart s := by
    unfold bank; rw [image_image]; rfl
  rw [e2, hbk, arc_image m0 m1, image_image, image_image, image_image]
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv0 : v₀ ≤ v := (φ ⟨lt s₀, i0⟩).2.trans hv.1.le
    have hφ : φ (φ.symm ⟨v, hv0⟩) = ⟨v, hv0⟩ := φ.apply_symm_apply _
    refine ⟨φ.symm ⟨v, hv0⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (φ.lt_symm_apply (x := ⟨lt s₀, i0⟩) (y := ⟨v, hv0⟩)).2 hv.1
    · exact (φ.symm_apply_lt (x := ⟨lt s₁, i1⟩) (y := ⟨v, hv0⟩)).2 hv.2
    · have := (k3 (φ.symm ⟨v, hv0⟩)).2
      rw [hφ] at this
      show packed (lam δ (unpack (pt (pk _)))) = pt (pk (a'.pos v))
      rw [unpack_pk, ← this]; rfl
  · rintro ⟨u, hu, rfl⟩
    have hu0 : r₀ ≤ u := i0.trans hu.1.le
    refine ⟨φ ⟨u, hu0⟩, ⟨φ.strictMono (show (⟨lt s₀, i0⟩ : Ici r₀) < ⟨u, hu0⟩ from hu.1),
      φ.strictMono (show (⟨u, hu0⟩ : Ici r₀) < ⟨lt s₁, i1⟩ from hu.2)⟩, ?_⟩
    show pt (pk _) = packed (lam δ (unpack (pt (pk (a.pos u)))))
    rw [unpack_pk, (k3 ⟨u, hu0⟩).2]; rfl

/-- **The moved lens is incident to the linked lines.** -/
theorem Frr.incident_mv (h : Frr l δ) {a a' c c' : Passage} (ha : ProperLine a.pos) (ha' : ProperLine a'.pos) (hc : ProperLine c.pos)
    (hc' : ProperLine c'.pos) (Ha : Lk a.pos a'.pos δ r₀ R) (Hc : Lk c.pos c'.pos δ r₁ R) (hR : ∀ ζ ∈ closure (points l.dom), R + 1 / 2 ≤ ζ.re)
    (hl : l.incident a c) : (mv l δ).incident a' c' := by
  obtain ⟨hv, hC, hw⟩ := hl
  have hR' : ∀ ζ ∈ closure (points l.dom), R ≤ ζ.re := fun ζ hζ => by linarith [hR ζ hζ]
  obtain ⟨a1, a2⟩ := h.wall_mv ha ha' Ha hR' hw.1 hw.2.2.1
  obtain ⟨c1, c2⟩ := h.wall_mv hc hc' Hc hR' hw.2.1 hw.2.2.2
  refine ⟨h.valid_mv, ?_, a1, c1, a2, c2⟩
  have hD : points l.dom ⊆ a.gapRegion c := comp_sub hC
  have sd : ∀ ζ ∈ closure (points l.dom), (ζ ∈ a.gapRegion c ↔ lam δ ζ ∈ a'.gapRegion c') := fun ζ hζ => by
    have oG : IsOpen (a.gapRegion c) := ha.sides.1.inter hc.sides.2.1
    by_cases h1 : ζ ∈ range a.pos
    · refine iff_of_false (fun h2 => disjoint_left.1 (ha.sides'.2.2.2.1 ▸ disjoint_compl_left) (.inl h2.1) h1) fun h2 => ?_
      obtain ⟨t, rfl⟩ := h1
      obtain ⟨k1, v₀, φ, k2, k3⟩ := Ha
      have ht : r₀ ≤ t := le_of_not_gt fun h3 => absurd (hR' _ hζ) (not_le.2 (k1 t h3.le))
      have h3 : lam δ (a.pos t) ∈ range a'.pos := ⟨_, (k3 ⟨t, ht⟩).2⟩
      exact disjoint_left.1 (ha'.sides'.2.2.2.1 ▸ disjoint_compl_left) (.inl h2.1) h3
    by_cases h2 : ζ ∈ range c.pos
    · refine iff_of_false (fun h3 => disjoint_left.1 (hc.sides'.2.2.2.1 ▸ disjoint_compl_left) (.inr h3.2) h2) fun h3 => ?_
      obtain ⟨t, rfl⟩ := h2
      obtain ⟨k1, v₀, φ, k2, k3⟩ := Hc
      have ht : r₁ ≤ t := le_of_not_gt fun h3 => absurd (hR' _ hζ) (not_le.2 (k1 t h3.le))
      have h4 : lam δ (c.pos t) ∈ range c'.pos := ⟨_, (k3 ⟨t, ht⟩).2⟩
      exact disjoint_left.1 (hc'.sides'.2.2.2.1 ▸ disjoint_compl_left) (.inr h3.2) h4
    exact and_congr (Ha.side ha ha' (h.far hζ) (hR ζ hζ) h1).2.1 (Hc.side hc hc' (h.far hζ) (hR ζ hζ) h2).2.2
  have oG' : IsOpen (a'.gapRegion c') := ha'.sides.1.inter hc'.sides.2.1
  have oG : IsOpen (a.gapRegion c) := ha.sides.1.inter hc.sides.2.1
  rw [h.dom]
  obtain ⟨z, hz, hzD⟩ := id hC
  have hzD' : z ∈ points l.dom := by rw [hzD]; exact mem_connectedComponentIn hz
  have hmz : lam δ z ∈ a'.gapRegion c' := (sd z (subset_closure hzD')).1 hz
  have hsub : lam δ '' points l.dom ⊆ a'.gapRegion c' := by
    rintro _ ⟨w, hw, rfl⟩; exact (sd w (subset_closure hw)).1 (hD hw)
  have hF : points l.dom ⊆ Far δ := subset_closure.trans h.far
  have hcon : IsPreconnected (points l.dom) := by rw [hzD]; exact isPreconnected_connectedComponentIn
  refine ⟨_, hmz, Subset.antisymm ((hcon.image _ ((lam_cont δ).mono hF)).subset_connectedComponentIn ⟨z, hzD', rfl⟩ hsub) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (open_lam l.dom.isOpen hF)
    ⟨_, mem_connectedComponentIn hmz, z, hzD', rfl⟩ ?_
  rintro y ⟨hy1, hy2⟩
  have hcl : closure (lam δ '' points l.dom) ⊆ lam δ '' closure (points l.dom) :=
    closure_minimal (image_mono subset_closure) (h.cpt.image_of_continuousOn ((lam_cont δ).mono h.far)).isClosed
  obtain ⟨w, hw, rfl⟩ := hcl hy1
  have hwG := (sd w hw).2 (connectedComponentIn_subset _ _ hy2)
  refine ⟨w, ?_, rfl⟩
  obtain ⟨v, hv, hvD⟩ := mem_closure_iff.1 hw _ (oG.connectedComponentIn (x := w)) (mem_connectedComponentIn hwG)
  rw [hzD] at hvD ⊢
  rw [connectedComponentIn_eq hvD, ← connectedComponentIn_eq hv]
  exact mem_connectedComponentIn hwG

end IGBlueprint.Lib.N50_2Fin.LastZ
