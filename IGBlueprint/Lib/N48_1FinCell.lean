import IGBlueprint.Lib.N29_9FinDet

/-!
# Node 48.1: small cells of two proper lines

`cell_at`: a time at which the lower line is off the upper line, between two contacts, is in a cell between these contacts.
`ends_of`, `banks_of`: the ends and the two walls of a lens whose domain is the inside of a given cell.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- The contacts of the lower line with the upper line. -/
def Con (f g : ℝ → ℂ) : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | lineArc f s ∈ lineArc g '' Icc 0 1}

theorem con_closed (hf : ProperLine f) (hg : ProperLine g) : IsCompact (Con f g) := by
  have h1 : IsClosed (lineArc g '' Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn (lineArc_continuousOn hg)).isClosed
  have h2 : IsClosed (Icc (0 : ℝ) 1 ∩ lineArc f ⁻¹' (lineArc g '' Icc (0 : ℝ) 1)) :=
    (lineArc_continuousOn hf).preimage_isClosed_of_isClosed isClosed_Icc h1
  exact isCompact_Icc.of_isClosed_subset h2 fun _ h => h.1

/-- **A cell around a time off the upper line.** -/
theorem cell_at (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {p s q : ℝ} (hp : p ∈ Con f g) (hq : q ∈ Con f g)
    (hps : p < s) (hsq : s < q) (hs : s ∉ Con f g) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ p ≤ s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ ≤ q := by
  have hK := con_closed hf hg
  obtain ⟨s₀, h0, hm0⟩ := (hK.inter_right (isClosed_Iic (a := s))).exists_isGreatest ⟨p, hp, hps.le⟩
  obtain ⟨s₁, h1, hm1⟩ := (hK.inter_right (isClosed_Ici (a := s))).exists_isLeast ⟨q, hq, hsq.le⟩
  have a0 : s₀ < s := lt_of_le_of_ne h0.2 fun h => hs (h ▸ h0.1)
  have a1 : s < s₁ := lt_of_le_of_ne h1.2 fun h => hs (h ▸ h1.1)
  obtain ⟨t₀, ht0, e0⟩ := h0.1.2
  obtain ⟨t₁, ht1, e1⟩ := h1.1.2
  refine ⟨s₀, s₁, t₀, t₁, ⟨h0.1.1.1, a0.trans a1, h1.1.1.2, ht0.1,
    contact_lt hf hg hfg h0.1.1 ht0 h1.1.1 ht1 e0.symm e1.symm (a0.trans a1), ht1.2, e0.symm, e1.symm, ?_⟩,
    hm0 ⟨hp, hps.le⟩, a0, a1, hm1 ⟨hq, hsq.le⟩⟩
  intro r hr t ht he
  have hrI : r ∈ Con f g := ⟨⟨h0.1.1.1.trans hr.1.le, hr.2.le.trans h1.1.1.2⟩, t, ht, he.symm⟩
  rcases le_total r s with h | h
  · exact absurd (hm0 ⟨hrI, h⟩) (not_le.2 hr.1)
  · exact absurd (hm1 ⟨hrI, h⟩) (not_le.2 hr.2)

variable {a c : Passage} {l : Lens}

/-- The ends of a lens over a given cell. -/
theorem ends_of (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos) (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) (h : Cell a.pos c.pos s₀ s₁ t₀ t₁)
    (hU' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :
    l.entry = pt (lineArc a.pos s₀) ∧ l.exit = pt (lineArc a.pos s₁) ∧
      closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
  obtain ⟨hw1, hw2, -, -⟩ := hw
  have hroom : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    show packed '' points l.dom = _
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this, image_comp, hU', image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam)]
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  have key : ∀ {p : Sph}, p ∈ closure l.room → p ∈ a.packedLine.trace → p ∈ c.packedLine.trace →
      ∃ s, (s = s₀ ∨ s = s₁) ∧ p = pt (lineArc a.pos s) := by
    intro p hp hpa hpc
    obtain ⟨s, hs, rfl⟩ := packed_point ha hpa
    obtain ⟨t, ht, he⟩ := packed_point hC hpc
    have he : lineArc a.pos s = lineArc c.pos t := OnePoint.coe_injective he
    rw [hcl] at hp
    obtain ⟨w, hw, hwe⟩ := hp
    have hwe : w = lineArc a.pos s := OnePoint.coe_injective hwe
    rw [hwe] at hw
    have hsI := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs hw
    refine ⟨s, ?_, rfl⟩
    rcases hsI.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases hsI.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    · exact absurd he (h.free s ⟨h1, h2⟩ t ht)
  have h0 : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have hbij := hv.2.2.2.1
  obtain ⟨s, hs, hen⟩ := key (hbij.mapsTo h0) hw1.1 hw2.1
  obtain ⟨s', hs', hex⟩ := key (hbij.mapsTo N4_5.pole_mem_closure_half) hw1.2.1 hw2.2.1
  have hne : s ≠ s' := by
    rintro rfl
    exact OnePoint.coe_ne_infty (0 : ℂ)
      (hbij.injOn h0 N4_5.pole_mem_closure_half (hen.trans hex.symm))
  have hsm : ∀ {r : ℝ}, (r = s₀ ∨ r = s₁) → r ∈ Icc (0 : ℝ) 1 := by
    rintro r (rfl | rfl)
    · exact h.s0I
    · exact h.s1I
  have hen' : l.entry = pt (lineArc a.pos s) := hen
  have hex' : l.exit = pt (lineArc a.pos s') := hex
  have hle : s ≤ s' := by
    rw [hen', hex'] at hw1
    exact (precedes_iff ha (hsm hs) (hsm hs')).1 hw1
  have hslt := h.slt
  refine ⟨?_, ?_, hcl⟩
  · rcases hs with rfl | rfl
    · exact hen'
    · rcases hs' with rfl | rfl
      · exact absurd hle (not_le.2 hslt)
      · exact absurd rfl hne
  · rcases hs' with rfl | rfl
    · rcases hs with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hle (not_le.2 hslt)
    · exact hex'

/-- The walls of a lens over a given cell. -/
theorem banks_of (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos) (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) (h : Cell a.pos c.pos s₀ s₁ t₀ t₁)
    (hU' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :
    bank l.chart .right = pt '' (lineArc a.pos '' Ioo s₀ s₁) ∧ bank l.chart .left = pt '' (lineArc c.pos '' Ioo t₀ t₁) := by
  obtain ⟨h1, h2, -⟩ := ends_of ha hC hac hv hw h hU'
  obtain ⟨-, -, hr, hl⟩ := hw
  constructor
  · rw [← hr, h1, h2]; exact (between_eq ha h.s0I h.s1I h.slt).2
  · rw [← hl, h1, h2, h.opening, h.closing]; exact (between_eq hC h.t0I h.t1I h.tlt).2

end IGBlueprint.Lib.N48_1Fin
