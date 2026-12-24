import IGBlueprint.Lib.N78_MymRed

/-!
# Node 78.1, `FitStep`: gates and tips in the lenses of the held path

`gate_point`: a common point of the held line and its copy over the entry of a lens, which is a double point, is the entry. `room_ends`: the ends of a lens are not
in its room. `tip_gap`: the turn of the tip in the gap is one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_OlfFin (Clock)

attribute [-instance] IGBlueprint.curveTopology

variable {P Q : Passage} {A : Curve} {l : Lens} {χ : ℝ → ℝ}

theorem exp_turn (k : ℤ) (z : ℂ) : Complex.exp (deck k z) = Complex.exp z := N29_1.exp_deck k z

/-- A finite point over the entry of a lens is a point of the line. -/
theorem entry_on {a : Passage} (ha : a.line) (hv : l.valid) (h : a.packedLine.precedes l.entry l.exit) {q : ℂ} (he : pt (Complex.exp q) = expPacked l.entry) :
    ∃ r, l.entry = packed (a.pos r) ∧ Complex.exp (a.pos r) = Complex.exp q := by
  obtain ⟨s, t, S⟩ := N77_5Second.exists_span hv ha h
  have h1 : N77_5FinFst.Len.ex a s = pt (Complex.exp q) := by rw [he, S.entry]
  obtain ⟨h2, h3⟩ := N77_5FinFst.Len.inner S.s0 (Complex.exp_ne_zero q) h1
  exact ⟨lt s, by rw [S.entry, N77_5Second.arc_mid h2], h3⟩

/-- **The point of the entry.** -/
theorem gate_point (T : Triple P Q (P.translate 1)) (C : Clock P.pos A χ) (hl : l.incident P (P.translate 1)) (hd : N78_SexFin.Double A (expPacked l.entry)) {q : ℂ}
    (h1 : q ∈ range P.pos) (h2 : q ∈ range (deck 1 ∘ P.pos)) (he : pt (Complex.exp q) = expPacked l.entry) : l.entry = packed q := by
  obtain ⟨a₁, e1, x1⟩ := entry_on T.ha hl.1 hl.2.2.1 he
  obtain ⟨a₂, e2, x2⟩ := entry_on T.hc hl.1 hl.2.2.2.1 he
  obtain ⟨b₁, y1⟩ := h1
  obtain ⟨b₂, y2⟩ := h2
  have y2 : deck 1 (P.pos b₂) = q := y2
  have e2 : l.entry = packed (deck 1 (P.pos a₂)) := e2
  have x2 : Complex.exp (deck 1 (P.pos a₂)) = Complex.exp q := x2
  rw [exp_turn] at x2
  have e3 : P.pos a₁ = deck 1 (P.pos a₂) := by rw [← N29_5.unpack_packed (P.pos a₁), ← e1, e2, N29_5.unpack_packed]
  obtain ⟨t, t', -, ht⟩ : ∃ t t' : ℝ, t < t' ∧ A.times (pt (Complex.exp q)) = {t, t'} := by
    rcases hd with h | ⟨z, -, h, t, t', h1, h2⟩
    · rw [← he] at h; exact absurd (OnePoint.coe_injective h) (Complex.exp_ne_zero _)
    · exact ⟨t, t', h1, by rw [he, h, h2]⟩
  have mem : ∀ r, Complex.exp (P.pos r) = Complex.exp q → χ r = t ∨ χ r = t' := fun r hr => by
    have h3 : χ r ∈ A.times (pt (Complex.exp q)) := ⟨Ioo_subset_Icc_self (C.mem r), by rw [C.run r, hr]⟩
    rw [ht] at h3; exact h3
  have inj := C.mono.injective
  have ne : ∀ (k : ℤ) (z : ℂ), k ≠ 0 → deck k z ≠ z := fun k z hk h => by
    have h3 := congrArg Complex.im h
    rw [N78_FlfFin.deck_im] at h3
    have h4 : fullTurn * k = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact N78_FlfFin.turn_ne h5
    · exact hk (by exact_mod_cast h5)
  have na : χ a₁ ≠ χ a₂ := fun h => ne 1 (P.pos a₂) one_ne_zero (by rw [← e3, inj h])
  have nb : χ b₁ ≠ χ b₂ := fun h => ne 1 (P.pos b₂) one_ne_zero (by rw [y2, ← y1, inj h])
  by_cases hab : χ b₁ = χ a₁
  · rw [e1, ← inj hab, y1]
  · exfalso
    have k1 := mem a₁ x1
    have k2 := mem a₂ x2
    have k3 := mem b₁ (by rw [y1])
    have k4 := mem b₂ (by rw [← y2, exp_turn])
    have c1 : χ b₁ = χ a₂ := by
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;> simp_all
    have c2 : χ b₂ = χ a₁ := by
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;> rcases k4 with k4 | k4 <;> simp_all
    refine ne 2 (P.pos a₁) two_ne_zero ?_
    have h5 : deck 1 (P.pos a₁) = P.pos a₂ := by rw [← inj c2, y2, ← y1, inj c1]
    rw [show (2 : ℤ) = 1 + 1 from rfl, ← N78_FlfFin.deck_deck, h5, ← e3]

theorem room_ends (hv : l.valid) {z : ℂ} (hz : z ∈ points l.dom) : packed z ≠ l.entry := fun h => by
  have h1 : N77_5FinFst.Len.inv l (packed z) ∈ half := N77_5FinFst.Len.inv_room hv (mem_image_of_mem _ hz)
  rw [h, show l.entry = l.chart (pt 0) from rfl, N77_5FinFst.Len.inv_left hv (N10_7.mem_closure_half_pt (by simp))] at h1
  exact StrongMarkov.pt_zero_not_mem_half h1

theorem dom_gap {a c : Passage} (hl : l.incident a c) : points l.dom ⊆ gap a c := by
  obtain ⟨x, -, e⟩ := hl.2.1
  rw [e]; exact connectedComponentIn_subset _ _

/-- **The turn of the tip.** -/
theorem tip_gap (hc : N77_2Fin.Core P.pos Q.pos) (hl : l.incident P (P.translate 1)) {τ : ℝ} (h : pt (Complex.exp (Q.pos τ)) ∈ pt '' l.physical) :
    Q.pos τ ∈ points l.dom := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
  have h1 : deck k (Q.pos τ) = z := by
    rw [hk]; unfold deck fullTurn; push_cast; ring
  have h2 : k = 0 := one_turn hc (t := τ) (by rw [h1]; exact dom_gap hl hz)
  rw [h2, N78_FlfFin.deck_zero] at h1
  rw [h1]; exact hz

end IGBlueprint.Lib.N78_Mym
