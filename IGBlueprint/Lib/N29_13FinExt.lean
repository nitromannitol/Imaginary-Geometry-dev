import IGBlueprint.Lib.N29_12FinStrip

/-!
# Node 29.13: the last exit from a side of a line

`no_return`: a path which obeys the rule at a line does not leave a side of it and come back.
`exists_last`: so a path which starts on one side and reaches the other has a time which splits it.
`exists_strip`: the starting point lies in a strip between two lines of the grid with a gap below the shift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

variable {l z : ℝ → ℂ} {S S' : Set ℂ} {k r D : ℝ}

theorem side_symm (hS : SidePair l S S') : SidePair l S' S := by
  rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem range_sub (hl : ProperLine l) (hS : SidePair l S S') : range l ⊆ closure S := fun x hx => by
  have h := hl.subset_closure_sides hx
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1
  · exact h.2

/-- A point which is not in the open side is in the other closed side. -/
theorem other_side (hl : ProperLine l) (hS : SidePair l S S') {x : ℂ} (h : x ∉ S') : x ∈ closure S := by
  obtain ⟨-, -, -, hcov⟩ := hS.props hl
  by_cases h1 : x ∈ range l
  · exact range_sub hl hS h1
  · have h2 : x ∈ S ∪ S' := hcov ▸ h1
    exact h2.elim (fun h3 => subset_closure h3) fun h3 => absurd h3 h

/-- **No return.** -/
theorem no_return (hl : ProperLine l) (hz : Continuous z) (hla : ∀ s, LocArc (ex z) s)
    (hR : ∀ s u, l s = z u → Con k D (ex l) (ex z) s u) (hS : SidePair l S S') {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (h1 : z r₁ ∈ S') (h2 : z r₂ ∈ S) (h3 : z r₃ ∈ S') : False := by
  obtain ⟨hSo, hS'o, hdis, -⟩ := hS.props hl
  by_cases hD : ∃ n : ℤ, D = n * period k
  · have h4 := one_sided hl hz hla fun s u h => (hR s u h).1 hD
    have h5 : range z ⊆ closure S ∨ range z ⊆ closure S' := by
      rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h4
      · exact h4.symm
    rcases h5 with h5 | h5
    · exact Set.disjoint_left.1 (hdis.symm.closure_right hS'o) h1 (h5 ⟨r₁, rfl⟩)
    · exact Set.disjoint_left.1 (hdis.closure_right hSo) h2 (h5 ⟨r₂, rfl⟩)
  · have hN : ∀ s u, l s = z u → NR k D (prj 0 l) (prj 0 z) s u := fun s u h => by
      simpa only [prj_zero] using (hR s u h).2 hD
    have hloc : ∀ t, LocArc (prj 0 z) t := by simpa only [prj_zero] using hla
    have harc : ∀ u v, u < v → ¬ z '' Icc u v ⊆ range l := fun u v huv h => by
      obtain ⟨t, -, s, hs, h1⟩ := N29_11Fin.exists_run hl hz hloc huv h
      exact h1.elim (hN s t hs).out (hN s t hs).rev
    obtain ⟨e, rfl, rfl⟩ : ∃ e, sd1 l e = S' ∧ sd1 l e.opp = S := by
      rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.right, rfl, rfl⟩
      · exact ⟨.left, rfl, rfl⟩
    have key : ∀ e' t, z t ∈ range l → Switches z (sd1 l e') (sd1 l e'.opp) t → Dir k D e' := by
      rintro e' t ⟨s, hs⟩ hsw
      obtain ⟨F, hF⟩ := exists_flat (x := prj 0 l) (s := s) (locArc_line hl 0 s)
      exact (hN s t hs).dir e' F hF ((switched_iff hl hz hs hF e').2 hsw)
    obtain ⟨t, -, ht, hsw⟩ := N29_1.exists_switch hl hz harc (side_symm hS) h12 h1 h2
    obtain ⟨t', -, ht', hsw'⟩ := N29_1.exists_switch hl hz harc hS h23 h2 h3
    have hop : e.opp.opp = e := by cases e <;> rfl
    have h5 := (key e t ht hsw).unique (key e.opp t' ht' (by rw [hop]; exact hsw'))
    cases e <;> exact Side.noConfusion h5

/-- **The last exit.** -/
theorem exists_last (hl : ProperLine l) (hz : Continuous z) (hS : SidePair l S S')
    (hno : ∀ r₁ r₂ r₃, r₁ < r₂ → r₂ < r₃ → z r₁ ∈ S' → z r₂ ∈ S → z r₃ ∈ S' → False)
    (hbot : ∀ᶠ t in atBot, z t ∈ S') (hex : ∃ t, z t ∈ S) :
    ∃ τ, (∀ t ≤ τ, z t ∈ closure S') ∧ (∀ t ≥ τ, z t ∈ closure S) ∧ ∃ᶠ t in 𝓝[<] τ, z t ∈ S' := by
  obtain ⟨-, hS'o, hdis, -⟩ := hS.props hl
  obtain ⟨t₀, ht₀⟩ := hex
  have hearly : ∀ t, ∃ s < t, z s ∈ S' := fun t => by
    obtain ⟨s, h1, h2⟩ := (hbot.and (eventually_lt_atBot t)).exists
    exact ⟨s, h2, h1⟩
  let A : Set ℝ := {t | z t ∈ S'}
  have hA : A.Nonempty := (hearly 0).imp fun _ h => h.2
  have hAb : BddAbove A := ⟨t₀, fun t ht => not_lt.1 fun h => by
    obtain ⟨s, h1, h2⟩ := hearly t₀
    exact hno s t₀ t h1 h h2 ht₀ ht⟩
  set τ := sSup A
  have h1 : ∀ t > τ, z t ∉ S' := fun t ht h => absurd (le_csSup hAb h) (not_le.2 ht)
  have h2 : z τ ∉ S' := fun h => by
    obtain ⟨t, h3, h4⟩ := (((hz.continuousAt.eventually (hS'o.mem_nhds h)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi τ))).exists
    exact h1 t h4 h3
  have h3 : ∃ᶠ t in 𝓝[<] τ, z t ∈ S' := by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨a, ha, hU'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
    obtain ⟨t, ht, hat⟩ := exists_lt_of_lt_csSup hA ha
    have h4 : t < τ := lt_of_le_of_ne (le_csSup hAb ht) fun h => h2 (h ▸ ht)
    exact ⟨t, hU' ⟨hat, h4⟩, ht⟩
  refine ⟨τ, fun t ht => ?_, fun t ht => ?_, h3⟩
  · rcases ht.eq_or_lt with rfl | ht
    · exact mem_closure_of_frequently_of_tendsto h3 ((hz.tendsto _).mono_left nhdsWithin_le_nhds)
    · refine other_side hl (side_symm hS) fun h => ?_
      obtain ⟨s, h4, h5⟩ := hearly t
      obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup hA ht
      exact hno s t a h4 hta h5 h ha
  · refine other_side hl hS ?_
    rcases ht.eq_or_lt with rfl | ht
    · exact h2
    · exact h1 t ht

/-- **The strip of the starting point.** -/
theorem exists_strip {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p)
    (hd : ∀ x y : ℝ, x < y → ∃ t ∈ T, x < t ∧ t < y) {u₀ : ℂ} (h0 : ∀ t ∈ T, u₀ ∉ range (p t)) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ < t₂ ∧ t₂ - t₁ < r ∧ u₀ ∈ upSet (p t₁) ∧ u₀ ∈ downSet (p t₂) := by
  have hr := G.pos
  obtain ⟨t, ht, -⟩ := hd 0 1 one_pos
  obtain ⟨M, hM⟩ := G.escape ht u₀
  let A : Set ℝ := {t | t ∈ T ∧ u₀ ∈ upSet (p t)}
  have hdj : ∀ t ∈ T, u₀ ∈ upSet (p t) → u₀ ∈ downSet (p t) → False := fun t ht a b =>
    Set.disjoint_left.1 (G.line t ht).sides.2.2.1 a b
  have hA : A.Nonempty := ⟨_, G.mem t ht (-M), (hM (-M)).1 le_rfl⟩
  have hAb : BddAbove A := ⟨t + M * r, fun a ha => not_lt.1 fun h =>
    hdj a ha.1 ha.2 (G.mono _ (G.mem t ht M) a ha.1 h.le ((hM M).2 le_rfl))⟩
  obtain ⟨t₁, a1, a2, a3⟩ := hd (sSup A - r / 2) (sSup A) (by linarith)
  obtain ⟨t₂, b1, b2, b3⟩ := hd (sSup A) (sSup A + r / 2) (by linarith)
  refine ⟨t₁, a1, t₂, b1, a3.trans b2, by linarith, ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := exists_lt_of_lt_csSup hA a3
    exact G.up a1 ha.1 h.le ha.2
  · obtain ⟨-, -, -, hcov, -⟩ := (G.line t₂ b1).sides
    have h : u₀ ∈ upSet (p t₂) ∪ downSet (p t₂) := hcov ▸ h0 t₂ b1
    exact h.resolve_left fun h1 => absurd (le_csSup hAb ⟨b1, h1⟩) (not_le.2 b2)

/-- **Translates of the closed sides.** -/
theorem deck_side {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p) {t₁ t₂ : ℝ} (h1 : t₁ ∈ T) (h2 : t₂ ∈ T)
    (h12 : t₂ - t₁ < r) {i : ℤ} {x : ℂ} :
    (0 < i → x ∈ closure (upSet (p t₁)) → deck i x ∈ closure (upSet (p t₂))) ∧
      (i < 0 → x ∈ closure (downSet (p t₂)) → deck i x ∈ closure (downSet (p t₁))) := by
  have hr := G.pos
  have htr : ∀ t ∈ T, ∀ z, (deck i z ∈ downSet (p (t + i * r)) ↔ z ∈ downSet (p t)) ∧
      (deck i z ∈ upSet (p (t + i * r)) ↔ z ∈ upSet (p t)) := fun t ht z => by
    have h1 := N29_1.sides_translate (G.line t ht) (G.line _ (G.mem t ht i))
      (w := ((2 * π * i : ℝ) : ℂ) * Complex.I) (by
        rw [← range_comp]
        exact congrArg range (funext fun s => by rw [G.shift t ht, deck_eq]; rfl)) z
    rw [deck_eq]
    exact ⟨h1.2, h1.1⟩
  have hdc : Continuous (deck i) := by
    have : deck i = fun z => z + ((2 * π * i : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq i z
    rw [this]; exact continuous_id.add continuous_const
  refine ⟨fun hi hx => ?_, fun hi hx => ?_⟩
  · have h3 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine closure_mono (G.up h2 (G.mem _ h1 i) (by nlinarith))
      (map_mem_closure hdc hx fun z hz => ((htr _ h1 z).2).2 hz)
  · have h3 : (i : ℝ) ≤ -1 := by exact_mod_cast (by omega : i ≤ -1)
    refine closure_mono (G.mono _ (G.mem _ h2 i) _ h1 (by nlinarith))
      (map_mem_closure hdc hx fun z hz => ((htr _ h2 z).1).2 hz)

end IGBlueprint.Lib.N29_13Fin
