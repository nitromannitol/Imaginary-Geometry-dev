import IGBlueprint.Lib.N29_1Crossing
import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem sides_near_contact {a b : Passage} {s t : ℝ} {φ : ℂ → ℂ}
    (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    (hφ : StraightChart a.pos s φ) :
    ∃ S T, SidePair a.pos S T ∧
      (∀ᶠ u in 𝓝 t, 0 < (φ (b.pos u)).im ↔ b.pos u ∈ S) ∧
      (∀ᶠ u in 𝓝 t, (φ (b.pos u)).im < 0 ↔ b.pos u ∈ T) := by
  obtain ⟨W, hW, S, T, hST, hsign⟩ := two_sided ha hφ
  obtain ⟨-, -, hdisj, hcov⟩ := hST.props ha
  have hw : ∀ᶠ u in 𝓝 t, b.pos u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  refine ⟨S, T, hST, ?_, ?_⟩
  · filter_upwards [hw] with u hu
    have hφu := hsign (b.pos u) hu
    refine ⟨hφu.1, fun huS => ?_⟩
    rcases lt_trichotomy (φ (b.pos u)).im 0 with h | h | h
    · exact (Set.disjoint_left.1 hdisj huS (hφu.2.1 h)).elim
    · have hnot : b.pos u ∈ (range a.pos)ᶜ := by rw [← hcov]; exact Or.inl huS
      exact (hnot (hφu.2.2 h)).elim
    · exact h
  · filter_upwards [hw] with u hu
    have hφu := hsign (b.pos u) hu
    refine ⟨hφu.2.1, fun huT => ?_⟩
    rcases lt_trichotomy (φ (b.pos u)).im 0 with h | h | h
    · exact h
    · have hnot : b.pos u ∈ (range a.pos)ᶜ := by rw [← hcov]; exact Or.inr huT
      exact (hnot (hφu.2.2 h)).elim
    · exact (Set.disjoint_left.1 hdisj (hφu.1 h) huT).elim

/-- A projected flattening detects switches between the two global open sides of the log line. -/
theorem switches_iff_projected {a b : Passage} {z : ℂ} {s t : ℝ} {F : Flattening}
    (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    (hF : F.straight (a.project z) s) :
    ∃ S T, SidePair a.pos S T ∧
      (F.switched .left (b.project z) t ↔ Switches b.pos S T t) ∧
      (F.switched .right (b.project z) t ↔ Switches b.pos T S t) := by
  obtain ⟨S, T, hST, hleft, hright⟩ := sides_near_contact ha hb hst (projectStraightChart hF)
  refine ⟨S, T, hST, ?_, ?_⟩
  · simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
      neg_one_mul, neg_pos, Switches, Passage.project]
    exact (frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).and
      (frequently_congr (hright.filter_mono nhdsWithin_le_nhds))
  · simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
      neg_one_mul, neg_pos, Switches, Passage.project]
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

/-- A crossing in log coordinates induces a crossing after projection if the projected receiver
admits a straightening at that contact. -/
theorem crossesAt_project_of_crossesAt {a b : Passage} {z : ℂ} {s t : ℝ} {e : Side}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (haI : a.I = univ) (hbI : b.I = univ)
    (haa : a.arg = logSecants a.I a.pos) (hba : b.arg = logSecants b.I b.pos)
    (hc : a.crossesAt b s t e) {F : Flattening} (hF : F.straight (a.project z) s) :
    ∃ e', (a.project z).crossesAt (b.project z) s t e' := by
  obtain ⟨⟨-, -, hst⟩, G, hG, hswitch⟩ := hc
  obtain ⟨S, T, hST, hleft, hright⟩ := sides_near_contact ha hb.cont hst (straightChart hG)
  cases e with
  | left =>
    have h : Switches b.pos S T t := by
      simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
        neg_one_mul, neg_pos] at hswitch
      exact ⟨(frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).1 hswitch.1,
        (frequently_congr (hright.filter_mono nhdsWithin_le_nhds)).1 hswitch.2⟩
    exact crossesAt_project_of_switch ha hb hst haI hbI haa hba hF hST h
  | right =>
    have h : Switches b.pos T S t := by
      simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
        neg_one_mul, neg_pos] at hswitch
      exact ⟨(frequently_congr (hright.filter_mono nhdsWithin_le_nhds)).1 hswitch.1,
        (frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).1 hswitch.2⟩
    have hTS : SidePair a.pos T S := by
      rcases hST with ⟨hS, hT⟩ | ⟨hS, hT⟩
      · exact Or.inr ⟨hT, hS⟩
      · exact Or.inl ⟨hT, hS⟩
    exact crossesAt_project_of_switch ha hb hst haI hbI haa hba hF hTS h

end IGBlueprint.Lib.N29_1
