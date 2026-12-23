import IGBlueprint.Lib.N29_5FinCurve

/-!
# Node 29.5: the partition for three ordered lines

`logPartition_of`: the deterministic form of node 29.5. The hypotheses are that the first line, the
middle line and the translate of the first line by one sheet are proper lines in this order, and that
the middle line shares no arc with the outer two.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {a b c : Passage}

/-- Every point of the gap has a lens around it. -/
theorem exists_incident (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hac : Below a.pos c.pos) {z : ℂ} (hz : z ∈ a.gapRegion c) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = connectedComponentIn (a.gapRegion c) z := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  have e : a.gapRegion c = Gap a.pos (deck 1 ∘ a.pos) := by rw [← hc]; rfl
  rw [e] at hz ⊢
  have hg := properLine_deck ha 1
  have hfg : Below a.pos (deck 1 ∘ a.pos) := hc ▸ hac
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, ht⟩ := exists_cell ha hg hfg hz
  obtain ⟨l, hv, hd, hen, hex, hr, hl⟩ := h.exists_lens ha hfg hin ht
  have hcomp := h.comp_eq ha hg hfg hin
  refine ⟨l, ⟨hv, ?_, ?_, ?_, ?_, ?_⟩, hd.trans hcomp.symm⟩
  · rw [e, hd, ← hcomp]; exact ⟨z, hz, rfl⟩
  · rw [hen, hex]; exact (precedes_iff ha h.s0I h.s1I).2 h.slt.le
  · rw [hen, hex, h.opening, h.closing, ← hc]; exact (precedes_iff hC h.t0I h.t1I).2 h.tlt.le
  · rw [hen, hex, hr]; exact (between_eq ha h.s0I h.s1I h.slt).2
  · rw [hen, hex, hl, h.opening, h.closing, ← hc]; exact (between_eq hC h.t0I h.t1I h.tlt).2

/-- **Every incident lens is given by a cell**, with entry and exit at its two ends. -/
theorem cell_of_incident (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hac : Below a.pos c.pos) {l : Lens} (hl : l.incident a c) :
    ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ l.entry = pt (lineArc a.pos s₀) ∧
      l.exit = pt (lineArc a.pos s₁) ∧ l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  obtain ⟨hv, ⟨z, hz, hU⟩, hw1, hw2, -, -⟩ := hl
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell ha hC hac (show z ∈ Gap a.pos c.pos from hz)
  have hU' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) :=
    hU.trans (h.comp_eq ha hC hac hin)
  have hroom : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    show packed '' points l.dom = _
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this, image_comp, hU', image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam)]
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  -- a common point of the two walls in the closed room is one of the two ends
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
  refine ⟨s₀, s₁, t₀, t₁, h, ?_, ?_, hroom⟩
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

/-- **Node 29.5 for three ordered lines.** -/
theorem logPartition_of (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos) (n1 : NoShare a.pos b.pos)
    (n2 : NoShare c.pos b.pos) : logPartition a b c := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  have hac := h1.trans h2
  have hfg : Below a.pos (deck 1 ∘ a.pos) := hc ▸ hac
  have e : a.gapRegion c = Gap a.pos (deck 1 ∘ a.pos) := by rw [← hc]; rfl
  have es : a.slitRegion = Slit a.pos := rfl
  refine ⟨packed_simple ha, packed_simple hb, packed_simple hC, ?_, ?_, ?_, ?_⟩
  · rw [e, es]; exact bijOn_gap ha hfg
  · intro U hU
    refine ⟨?_, ?_⟩
    · rw [es]; exact exp_comp ha hfg (e ▸ hU)
    · obtain ⟨z, hz, rfl⟩ := hU
      exact exists_incident ha hc hac hz
  · intro l hl
    obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := cell_of_incident ha hc hac hl
    obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hσ, e0, e1⟩ := h.exists_times ha hb hC h1 h2
    have hbt := between_eq hb hσ₀ hσ₁ hσ
    have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
      rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
    refine ⟨?_, ?_, ?_⟩
    · rw [hen, hex, ← e0, ← e1]; exact (precedes_iff hb hσ₀ hσ₁).2 hσ.le
    · have hpt : Injective pt := fun x y he => OnePoint.coe_injective he
      rw [hen, hex, ← e0, ← e1, hbt.1, hcl, packed_trace hb, ← image_inter hpt]
      congr 1
      ext w
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact ⟨⟨τ, Icc_subset_Icc hσ₀.1 hσ₁.2 hτ, rfl⟩,
          h.times_mem ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 hτ⟩
      · rintro ⟨⟨τ, hτ, rfl⟩, hw⟩
        exact ⟨τ, h.mem_times ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 hτ hw, rfl⟩
    · obtain ⟨τ, hτ, hw⟩ := h.enters ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 n1 n2
      rw [hen, hex, ← e0, ← e1, hbt.2, hroom]
      exact ⟨_, ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩, ⟨_, hw, rfl⟩⟩
  · intro l j hl hj hlj
    obtain ⟨s₀, s₁, t₀, t₁, h, -, hex, -⟩ := cell_of_incident ha hc hac hl
    obtain ⟨s₀', s₁', t₀', t₁', h', hen', -, -⟩ := cell_of_incident ha hc hac hj
    obtain ⟨σ₀, σ₁, -, hσ₁, -, -, e1⟩ := h.exists_times ha hb hC h1 h2
    obtain ⟨σ₀', σ₁', hσ₀', -, -, e0', -⟩ := h'.exists_times ha hb hC h1 h2
    rw [hex, hen'] at hlj
    have hle := (precedes_iff ha h.s1I h'.s0I).1 hlj
    constructor
    · rw [hex, hen', h.closing, h'.opening]
      exact (precedes_iff hC h.t1I h'.t0I).2
        ((contact_le_iff ha hC hac h.s1I h.t1I h'.s0I h'.t0I h.closing h'.opening).1 hle)
    · rw [hex, hen', ← e1, ← e0']
      exact (precedes_iff hb hσ₁ hσ₀').2
        ((contact_le_iff ha hb h1 h.s1I hσ₁ h'.s0I hσ₀' e1.symm e0'.symm).1 hle)

end IGBlueprint.Lib.N29_5Fin
