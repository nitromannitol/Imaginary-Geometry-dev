import IGBlueprint.Lib.N29_1Z

set_option autoImplicit false

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N29_1
variable {f : ℝ → ℂ}

/-- A directed switch has visits approaching from each side of its time. -/
def Switches (b : ℝ → ℂ) (S T : Set ℂ) (t : ℝ) : Prop :=
  (∃ᶠ u in 𝓝[<] t, b u ∈ S) ∧ (∃ᶠ u in 𝓝[>] t, b u ∈ T)

/-- Opposite-side visits force a directed switch at a contact, provided the path has no
interval on the line. The switch occurs at the last exit from the first open side. -/
theorem exists_switch (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    {S T : Set ℂ} (hST : SidePair f S T) {u v : ℝ} (huv : u < v)
    (hu : b u ∈ S) (hv : b v ∈ T) :
    ∃ t ∈ Ioo u v, b t ∈ range f ∧ Switches b S T t := by
  obtain ⟨hS, hT, hdisj, hcov⟩ := hST.props hf
  let A : Set ℝ := {r | r ∈ Icc u v ∧ b r ∈ S}
  have huA : u ∈ A := ⟨⟨le_rfl, huv.le⟩, hu⟩
  have hAne : A.Nonempty := ⟨u, huA⟩
  have hAbdd : BddAbove A := ⟨v, fun r hr => hr.1.2⟩
  let t := sSup A
  have hut : u ≤ t := le_csSup hAbdd huA
  have htv : t ≤ v := csSup_le hAne fun r hr => hr.1.2
  have hbefore : ∀ ε > 0, ∃ a, t - ε < a ∧ a ≤ t ∧ b a ∈ S := by
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hAne (show t - ε < t by linarith)
    exact ⟨a, hlt, le_csSup hAbdd ha, ha.2⟩
  have hafter : ∀ a, t < a → a ≤ v → b a ∉ S := fun a ha hav haS =>
    (not_le_of_gt ha) (le_csSup hAbdd ⟨⟨hut.trans ha.le, hav⟩, haS⟩)
  have hnotT : b t ∉ T := by
    intro htT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hT.preimage hb) t htT
    obtain ⟨a, ha, hat, haS⟩ := hbefore ε hε
    have haT : b a ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    exact Set.disjoint_left.1 hdisj haS haT
  have htv' : t < v := lt_of_le_of_ne htv (fun h => hnotT (h.symm ▸ hv))
  have hnotS : b t ∉ S := by
    intro htS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage hb) t htS
    let a := min (t + ε / 2) v
    have hta : t < a := lt_min (by linarith) htv'
    have hav : a ≤ v := min_le_right _ _
    apply hafter a hta hav
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ha := min_le_left (t + ε / 2) v
    change a ≤ t + ε / 2 at ha
    constructor <;> linarith
  have hut' : u < t := lt_of_le_of_ne hut (fun h => hnotS (h ▸ hu))
  have htline : b t ∈ range f := by
    by_contra h
    exact hnotT (hST.mem hf h hnotS)
  refine ⟨t, ⟨hut', htv'⟩, htline, ?_, ?_⟩
  · intro he
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
    obtain ⟨a, ha, hat, haS⟩ := hbefore ε hε
    have hat' : a < t := lt_of_le_of_ne hat (fun h => hnotS (h ▸ haS))
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hat' haS
  · intro he
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
    let δ := min (ε / 2) (v - t)
    have hδ : 0 < δ := lt_min (by linarith) (sub_pos.2 htv')
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδv : δ ≤ v - t := min_le_right _ _
    apply harc (t + δ / 2) (t + δ) (by linarith)
    rintro _ ⟨a, ha, rfl⟩
    have hta : t < a := by linarith [ha.1]
    have hav : a ≤ v := by linarith [ha.2]
    have haT : b a ∉ T := hball (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ha.2]) hta
    by_contra h
    exact haT (hST.mem hf h (hafter a hta hav))

/-- When all contacts forbid a switch in the reverse direction, there is at most one switch
in the forward direction. -/
theorem switches_subsingleton (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    {S T : Set ℂ} (hST : SidePair f S T)
    (hreverse : ∀ t, b t ∈ range f → ¬ Switches b T S t) :
    {t : ℝ | Switches b S T t}.Subsingleton := by
  have hTS : SidePair f T S := by
    rcases hST with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hordered : ∀ ⦃s t⦄, s < t → Switches b S T s → Switches b S T t → False := by
    intro s t hst hs ht
    obtain ⟨u, huT, hut⟩ := (hs.2.and_eventually
      ((eventually_lt_nhds hst).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨v, hvS, huv⟩ := (ht.1.and_eventually
      ((eventually_gt_nhds hut).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨r, -, hr, hsw⟩ := exists_switch hf hb harc hTS huv huT hvS
    exact hreverse r hr hsw
  intro s hs t ht
  rcases lt_trichotomy s t with h | h | h
  · exact (hordered h hs ht).elim
  · exact h
  · exact (hordered h ht hs).elim

/-- Rational source-side visits used to locate a switch. -/
def rationalVisits (b : ℝ → ℂ) (S : Set ℂ) : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' {q | b (q : ℝ) ∈ S}

/-- The crossing time is the supremum of the rational source-side visits. -/
theorem switch_eq_sSup_rationalVisits (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    {S T : Set ℂ} (hST : SidePair f S T)
    (hreverse : ∀ t, b t ∈ range f → ¬ Switches b T S t)
    {t : ℝ} (hsw : Switches b S T t) :
    (rationalVisits b S).Nonempty ∧ BddAbove (rationalVisits b S) ∧
      sSup (rationalVisits b S) = t := by
  obtain ⟨hS, -, -, -⟩ := hST.props hf
  have hTS : SidePair f T S := by
    rcases hST with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hbefore : ∀ a < t, ∃ q : ℚ, a < (q : ℝ) ∧ b (q : ℝ) ∈ S := by
    intro a hat
    obtain ⟨u, ⟨huS, _⟩, hau⟩ := ((frequently_nhdsWithin_iff.1 hsw.1).and_eventually
      (eventually_gt_nhds hat)).exists
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage hb) u huS
    obtain ⟨q, huq, hqu⟩ := exists_rat_btwn (show u < u + ε by linarith)
    exact ⟨q, hau.trans huq, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)⟩
  have hupper : ∀ u ∈ rationalVisits b S, u ≤ t := by
    rintro _ ⟨q, hqS, rfl⟩
    by_contra hq
    have htq : t < (q : ℝ) := lt_of_not_ge hq
    obtain ⟨u, huT, huq⟩ := (hsw.2.and_eventually
      ((eventually_lt_nhds htq).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨v, -, hv, hsw'⟩ := exists_switch hf hb harc hTS huq huT hqS
    exact hreverse v hv hsw'
  have hbd : BddAbove (rationalVisits b S) := ⟨t, hupper⟩
  obtain ⟨q, -, hq⟩ := hbefore (t - 1) (by linarith)
  have hne : (rationalVisits b S).Nonempty := ⟨_, q, hq, rfl⟩
  refine ⟨hne, hbd, le_antisymm (csSup_le hne hupper) ?_⟩
  by_contra h
  obtain ⟨q, hq, hqS⟩ := hbefore (sSup (rationalVisits b S)) (lt_of_not_ge h)
  exact (not_le_of_gt hq) (le_csSup hbd ⟨q, hqS, rfl⟩)

/-- A switch located by rational visits is measurable on any measurable event on which those
visits have a finite supremum. The extension takes value zero off the event. -/
theorem measurable_rationalVisit_sup {Ω : Type} [MeasurableSpace Ω] {b : Ω → ℝ → ℂ}
    {S : Ω → Set ℂ} {E : Set Ω} (hE : MeasurableSet E)
    (hm : ∀ q : ℚ, MeasurableSet {ω | b ω (q : ℝ) ∈ S ω})
    (hvis : ∀ ω ∈ E, (rationalVisits (b ω) (S ω)).Nonempty ∧
      BddAbove (rationalVisits (b ω) (S ω))) :
    Measurable (fun ω => if ω ∈ E then sSup (rationalVisits (b ω) (S ω)) else 0) := by
  classical
  apply measurable_of_Ioi
  intro a
  have heq : (fun ω => if ω ∈ E then sSup (rationalVisits (b ω) (S ω)) else 0) ⁻¹' Ioi a =
      (⋃ q : {q : ℚ // a < (q : ℝ)}, E ∩ {ω | b ω (q : ℝ) ∈ S ω}) ∪
        (if a < 0 then Eᶜ else ∅) := by
    ext ω
    by_cases hω : ω ∈ E
    · have hnone : ω ∉ (if a < 0 then Eᶜ else ∅) := by split <;> simp [hω]
      simp only [mem_preimage, mem_Ioi, mem_union, hnone, or_false,
        mem_iUnion, mem_inter_iff, hω, true_and, mem_ofPred_eq, ite_true]
      obtain ⟨hne, hbd⟩ := hvis ω hω
      rw [lt_csSup_iff hbd hne]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, haq⟩
        exact ⟨⟨q, haq⟩, hq⟩
      · rintro ⟨⟨q, haq⟩, hq⟩
        exact ⟨q, ⟨q, hq, rfl⟩, haq⟩
    · by_cases ha : a < 0 <;> simp [hω, ha]
  rw [heq]
  have hend : MeasurableSet (if a < 0 then Eᶜ else ∅) := by
    by_cases ha : a < 0 <;> simp [ha, hE.compl]
  exact (MeasurableSet.iUnion fun q : {q : ℚ // a < (q : ℝ)} => hE.inter (hm q)).union hend

end IGBlueprint.Lib.N29_1
