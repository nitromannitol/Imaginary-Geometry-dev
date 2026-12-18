import IGBlueprint.Lib.N29_1Contact
import IGBlueprint.Lib.N29_1Deck

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- A path contained in either closed side cannot switch between the two open sides. -/
theorem no_switch_of_closed_side {a b : ℝ → ℂ} (ha : ProperLine a)
    (hside : range b ⊆ closure (upSet a) ∨ range b ⊆ closure (downSet a))
    {S T : Set ℂ} (hST : SidePair a S T) (t : ℝ) : ¬ Switches b S T t := by
  obtain ⟨hU,hD,hdis, -⟩ := ha.sides
  intro hsw
  obtain ⟨u, hu⟩ := hsw.1.exists
  obtain ⟨v, hv⟩ := hsw.2.exists
  rcases hST with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hside with h | h
  · exact Set.disjoint_left.1 (hdis.symm.closure_right hD) hv (h (mem_range_self v))
  · exact Set.disjoint_left.1 (hdis.closure_right hU) hu (h (mem_range_self u))
  · exact Set.disjoint_left.1 (hdis.symm.closure_right hD) hu (h (mem_range_self u))
  · exact Set.disjoint_left.1 (hdis.closure_right hU) hv (h (mem_range_self v))

/-- A projected crossing at equal lifted positions is impossible if the second
lift is contained in one closed side of the first. -/
theorem no_projected_cross_of_closed_side {a b : Passage} {z : ℂ} {s t : ℝ} {e : Side}
    (ha : ProperLine a.pos) (hb : Continuous b.pos) (hst : a.pos s = b.pos t)
    (hside : range b.pos ⊆ closure (upSet a.pos) ∨ range b.pos ⊆ closure (downSet a.pos)) :
    ¬ (a.project z).crossesAt (b.project z) s t e := by
  rintro ⟨-, F, hF, hs⟩
  obtain ⟨S,T,hST,hleft,hright⟩ := switches_iff_projected ha hb hst hF
  cases e
  · exact no_switch_of_closed_side ha hside hST t (hleft.1 hs)
  · have hTS : SidePair a.pos T S := by
      rcases hST with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    exact no_switch_of_closed_side ha hside hTS t (hright.1 hs)

/-- The same conclusion holds for crossings of the lifted passages themselves. -/
theorem no_lifted_cross_of_closed_side {a b : Passage} {s t : ℝ} {e : Side}
    (ha : ProperLine a.pos) (hb : Continuous b.pos)
    (hside : range b.pos ⊆ closure (upSet a.pos) ∨ range b.pos ⊆ closure (downSet a.pos)) :
    ¬ a.crossesAt b s t e := by
  rintro ⟨⟨-, -, hst⟩, G, hG, hswitch⟩
  obtain ⟨S, T, hST, hleft, hright⟩ := sides_near_contact ha hb hst (straightChart hG)
  cases e with
  | left =>
    have h : Switches b.pos S T t := by
      simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
        neg_one_mul, neg_pos] at hswitch
      exact ⟨(frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).1 hswitch.1,
        (frequently_congr (hright.filter_mono nhdsWithin_le_nhds)).1 hswitch.2⟩
    exact no_switch_of_closed_side ha hside hST t h
  | right =>
    have h : Switches b.pos T S t := by
      simp only [Flattening.switched, Flattening.height, Side.opp, Side.sign, neg_neg, one_mul,
        neg_one_mul, neg_pos] at hswitch
      exact ⟨(frequently_congr (hright.filter_mono nhdsWithin_le_nhds)).1 hswitch.1,
        (frequently_congr (hleft.filter_mono nhdsWithin_le_nhds)).1 hswitch.2⟩
    have hTS : SidePair a.pos T S := by
      rcases hST with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    exact no_switch_of_closed_side ha hside hTS t h

/-- Global closed-side comparisons at every deck rule out projected crossings,
because every projected contact lifts to some common deck position. -/
theorem no_projected_crossPairs_of_closed_sides {p : Seed} {θ φ : ℝ} {γ δ : Ray}
    (hline : ∀ i j : ℤ, IsLine (Passage.logLine ⊤ γ p θ i) ∧ IsLine (Passage.logLine ⊤ δ p φ j))
    (hside : ∀ i j : ℤ,
      range (Passage.logLine ⊤ δ p φ j).pos ⊆ closure (upSet (Passage.logLine ⊤ γ p θ i).pos) ∨
      range (Passage.logLine ⊤ δ p φ j).pos ⊆ closure (downSet (Passage.logLine ⊤ γ p θ i).pos)) :
    ((Passage.logLine ⊤ γ p θ 0).project 0).crossPairs ((Passage.logLine ⊤ δ p φ 0).project 0) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  rintro ⟨s,t⟩ ⟨e, hc⟩
  have he := hc.1.2.2
  have hExp : Complex.exp ((Passage.logLine ⊤ γ p θ 0).pos s) =
      Complex.exp ((Passage.logLine ⊤ δ p φ 0).pos t) := by simpa [Passage.project] using he
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hExp
  have hst : (Passage.logLine ⊤ γ p θ 0).pos s = (Passage.logLine ⊤ δ p φ j).pos t := by
    change deck 0 (Ray.logPath ⊤ γ s) = deck j (Ray.logPath ⊤ δ t)
    change deck 0 (Ray.logPath ⊤ γ s) = deck 0 (Ray.logPath ⊤ δ t) + _ at hj
    rw [hj]
    simp [deck, fullTurn]
    ring
  have hcross := (crossesAt_project_iff ⊤ ⊤ γ δ p θ φ 0 j s t e).2 hc
  exact no_projected_cross_of_closed_side (properLine_of_isLine (hline 0 j).1)
    (hline 0 j).2.2.1 hst (hside 0 j) hcross

end IGBlueprint.Lib.N29_1
