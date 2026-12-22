import IGBlueprint.Lib.N29_14FinArc
import IGBlueprint.Lib.N29_8GeoLens

/-!
# Node 29.14: a simple ray has one lens

`Solo`: the line of the ray and its next sheet are disjoint and ordered, and the complement of the ray is connected.
Then every lens is the whole region between the two sheets (`Solo.dom`), and its ends are the two ends of the strip
(`Solo.ends`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Geo

/-- A simple ray, read by its line. -/
structure Solo (a : PlaneRay) : Prop where
  fine : Fine a
  below : Below a.tipLog (deck 1 ∘ a.tipLog)
  inj : Function.Injective a.η
  conn : IsPreconnected (slit a)

variable {a : PlaneRay} {p : Seed} {θ : ℝ} {l l' : Lens}

theorem slit_addIndex (e : PlaneRay) (j : ℤ) : slit (e.addIndex j) = slit e := rfl

theorem solo_of {e : PlaneRay} (h : Nice e) (hf : Fine e) (hi : Function.Injective e.η) {j : ℤ}
    (hb : Below (e.addIndex j).tipLog (deck 1 ∘ (e.addIndex j).tipLog)) : Solo (e.addIndex j) :=
  ⟨hf.addIndex j, hb, hi, by rw [slit_addIndex]; exact slit_preconnected h hf hi⟩

theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

/-- Points of two lines with the same exponential are points of the same ray. -/
theorem eta_of_exp {b : PlaneRay} (ha : Fine a) (hb : Fine b) {m n : ℤ} {s t : ℝ}
    (h : deck m (a.tipLog s) = deck n (b.tipLog t)) : a.η s = b.η t := by
  have h1 := congrArg Complex.exp h
  rwa [N29_5Fin.exp_deck, N29_5Fin.exp_deck, ha.exp, hb.exp] at h1

namespace Solo
variable (h : Solo a)
include h

/-- The line and its next sheet have no common point. -/
theorem free (s t : ℝ) : a.tipLog s ≠ deck 1 (a.tipLog t) := by
  intro he
  have h1 : a.η s = a.η t := eta_of_exp (m := 0) (n := 1) h.fine h.fine (by rw [deck_zero']; exact he)
  rw [h.inj h1] at he
  exact N29_5Fin.deck_ne (show (0 : ℤ) ≠ 1 by norm_num) (a.tipLog t) ((deck_zero' _).trans he)

/-- **The ends of every lens are the ends of the strip.** -/
theorem ends (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    l.entry = pt (-1) ∧ l.exit = pt 1 := by
  have a2 := sheet_zero h.fine p θ
  have c2 := (sheet_line h.fine p θ 1).2.1
  have hac : Below (sheets p θ a.sequence 0).pos (sheets p θ a.sequence 1).pos := by rw [a2, c2]; exact h.below
  have ha : ProperLine (sheets p θ a.sequence 0).pos := a2 ▸ h.fine.line
  obtain ⟨s₀, s₁, t₀, t₁, C, hen, hex, -⟩ := cell_of_incident ha (by rw [a2, c2]) hac hl
  have key : ∀ {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      lineArc (sheets p θ a.sequence 0).pos s ≠ lineArc (sheets p θ a.sequence 1).pos t := by
    intro s t hs ht he
    have ht' : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (by rw [← he]; exact lineArc_mem hs)
    rw [lineArc_mid hs, lineArc_mid ht', a2, c2] at he
    exact h.free _ _ (pk_injective he)
  have h0 : s₀ = 0 := by
    rcases C.s0.eq_or_lt with h1 | h1
    · exact h1.symm
    · exact absurd C.opening (key ⟨h1, C.slt.trans_le C.s1⟩ ⟨C.t0, C.tlt.le.trans C.t1⟩)
  have h1 : s₁ = 1 := by
    rcases C.s1.eq_or_lt with h2 | h2
    · exact h2
    · exact absurd C.closing (key ⟨C.s0.trans_lt C.slt, h2⟩ ⟨C.t0.trans C.tlt.le, C.t1⟩)
  rw [hen, hex, h0, h1, lineArc_zero, lineArc_one]
  exact ⟨rfl, rfl⟩

/-- **Every lens is the whole strip between the two sheets.** -/
theorem dom (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    points l.dom = Gap a.tipLog (deck 1 ∘ a.tipLog) := by
  have h1 := hl.2.1
  rw [gap_sheets h.fine] at h1
  have hb := bijOn_gap h.fine.line h.below
  have hsub : points l.dom ⊆ Gap a.tipLog (deck 1 ∘ a.tipLog) := by
    obtain ⟨z, -, hz⟩ := h1
    rw [hz]; exact connectedComponentIn_subset _ _
  obtain ⟨w, hw, he⟩ := exp_comp h.fine.line h.below h1
  rw [← slit_eq h.fine] at hw he
  rw [h.conn.connectedComponentIn hw, slit_eq h.fine, ← hb.image_eq] at he
  exact (hb.injOn.image_eq_image_iff hsub subset_rfl).1 he

theorem dom_unique (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hl' : l'.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) : l'.dom = l.dom :=
  TopologicalSpace.Opens.ext ((h.dom hl').trans (h.dom hl).symm)

/-- **The second line runs through the lens at all times.** -/
theorem times {b : PlaneRay} {c : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {ρ : ℝ → ℂ}
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (T : Trip b l c t₀ t₁ χ ρ) (t : ℝ) :
    t ∈ timesIn l b := by
  obtain ⟨h1, h2⟩ := h.ends hl
  have h01 : t₀ < t₁ := by
    have h3 := T.trav.mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    rwa [T.trav.zero, T.trav.one] at h3
  have h3 : t₀ = 0 := by
    refine lineArc_injOn T.line ⟨T.t0, h01.le.trans T.t1⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [lineArc_zero]; exact OnePoint.coe_injective (T.en.symm.trans h1)
  have h4 : t₁ = 1 := by
    refine lineArc_injOn T.line ⟨T.t0.trans h01.le, T.t1⟩ ⟨zero_le_one, le_rfl⟩ ?_
    rw [lineArc_one]; exact OnePoint.coe_injective (T.ex.symm.trans h2)
  rw [T.mem_iff, h3, h4]
  exact il_mem t

end Solo
end IGBlueprint.Lib.N29_14Fin
