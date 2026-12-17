import IGBlueprint.Lib.N29_1Crossing
import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- A projected flattening detects switches between the two global open sides of the log line. -/
theorem switches_iff_projected {a b : Passage} {z : ℂ} {s t : ℝ} {F : Flattening}
    (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    (hF : F.straight (a.project z) s) :
    ∃ S T, SidePair a.pos S T ∧
      (F.switched .left (b.project z) t ↔ Switches b.pos S T t) ∧
      (F.switched .right (b.project z) t ↔ Switches b.pos T S t) := by
  let φ := fun w => F.F (Complex.exp w + z)
  obtain ⟨W, hW, S, T, hST, hφ⟩ := two_sided ha (projectStraightChart hF)
  obtain ⟨-, -, hdisj, hcov⟩ := hST.props ha
  have hw : ∀ᶠ u in 𝓝 t, b.pos u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  have hleft : ∀ᶠ u in 𝓝 t, (0 < F.height .left (b.project z) u) ↔ b.pos u ∈ S := by
    filter_upwards [hw] with u hu
    have hφu := hφ (b.pos u) hu
    simp only [Flattening.height, Side.sign, neg_neg, one_mul]
    change 0 < (φ (b.pos u)).im ↔ b.pos u ∈ S
    refine ⟨hφu.1, fun huS => ?_⟩
    rcases lt_trichotomy (φ (b.pos u)).im 0 with h | h | h
    · exact (Set.disjoint_left.1 hdisj huS (hφu.2.1 h)).elim
    · have hnot : b.pos u ∈ (range a.pos)ᶜ := by
        rw [← hcov]
        exact Or.inl huS
      exact (hnot (hφu.2.2 h)).elim
    · exact h
  have hright : ∀ᶠ u in 𝓝 t, (0 < F.height .right (b.project z) u) ↔ b.pos u ∈ T := by
    filter_upwards [hw] with u hu
    have hφu := hφ (b.pos u) hu
    simp only [Flattening.height, Side.sign, neg_one_mul, neg_pos]
    change (φ (b.pos u)).im < 0 ↔ b.pos u ∈ T
    refine ⟨hφu.2.1, fun huT => ?_⟩
    rcases lt_trichotomy (φ (b.pos u)).im 0 with h | h | h
    · exact h
    · have hnot : b.pos u ∈ (range a.pos)ᶜ := by
        rw [← hcov]
        exact Or.inr huT
      exact (hnot (hφu.2.2 h)).elim
    · exact (Set.disjoint_left.1 hdisj (hφu.1 h) huT).elim
  refine ⟨S, T, hST, ?_, ?_⟩
  · simp only [Flattening.switched, Side.opp, Switches]
    exact (frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).and
      (frequently_congr (hright.filter_mono nhdsWithin_le_nhds))
  · simp only [Flattening.switched, Side.opp, Switches]
    exact (frequently_congr (hright.filter_mono nhdsWithin_le_nhds)).and
      (frequently_congr (hleft.filter_mono nhdsWithin_le_nhds))

/-- A directed switch of proper log passages at a contact gives a crossing of the projected
passages whenever there is a straightening of the projected receiving passage there. -/
theorem crossesAt_project_of_switch {a b : Passage} {z : ℂ} {s t : ℝ} {F : Flattening}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hst : a.pos s = b.pos t)
    (haI : a.I = univ) (hbI : b.I = univ)
    (haa : a.arg = logSecants a.I a.pos) (hba : b.arg = logSecants b.I b.pos)
    (hF : F.straight (a.project z) s) {S T : Set ℂ} (hST : SidePair a.pos S T)
    (hsw : Switches b.pos S T t) : ∃ e, (a.project z).crossesAt (b.project z) s t e := by
  obtain ⟨U, V, hUV, hleft, hright⟩ := switches_iff_projected ha hb.cont hst hF
  have hpaired : (a.project z).pairedAt (b.project z) s t :=
    ⟨project_localArc_of_logSecants haI ha haa z s, project_localArc_of_logSecants hbI hb hba z t,
      by rw [show (a.project z).pos s = Complex.exp (a.pos s) + z from rfl, hst]; rfl⟩
  have horder : (S = U ∧ T = V) ∨ (S = V ∧ T = U) := by
    rcases hST with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
    · exact Or.inl ⟨hS.trans hU.symm, hT.trans hV.symm⟩
    · exact Or.inr ⟨hS.trans hV.symm, hT.trans hU.symm⟩
    · exact Or.inr ⟨hS.trans hV.symm, hT.trans hU.symm⟩
    · exact Or.inl ⟨hS.trans hU.symm, hT.trans hV.symm⟩
  rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.left, hpaired, F, hF, hleft.2 hsw⟩
  · exact ⟨.right, hpaired, F, hF, hright.2 hsw⟩

end IGBlueprint.Lib.N29_1
