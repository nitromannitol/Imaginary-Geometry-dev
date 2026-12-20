import IGBlueprint.Lib.N29_1DeckCrossEvent

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- A finite integer bound on the exceptional decks at an observed point.
The bound can be selected measurably using the Borel side tests. -/
theorem exists_measurable_extreme_bound {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℂ} {z : Ω → ℂ}
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hzm : Measurable z) :
    ∃ K : Ω → ℕ, Measurable K ∧ ∀ ω, ProperLine (f ω) →
      (∀ i : ℤ, i < -(K ω : ℤ) → z ω ∈ upSet (deck i ∘ f ω)) ∧
      (∀ i : ℤ, (K ω : ℤ) < i → z ω ∈ downSet (deck i ∘ f ω)) := by
  classical
  choose U hUm hU using fun i : ℤ =>
    exists_measurableSet_mem_upSet' (f := fun ω => deck i ∘ f ω)
      (fun q => (hfm q).add measurable_const) hzm
  choose D hDm hD using fun i : ℤ =>
    exists_measurableSet_mem_downSet (f := fun ω => deck i ∘ f ω)
      (fun q => (hfm q).add measurable_const) hzm
  let OK := fun ω (k : ℕ) => (∀ i : ℤ, i < -(k : ℤ) → ω ∈ U i) ∧
    (∀ i : ℤ, (k : ℤ) < i → ω ∈ D i)
  have hOK (k : ℕ) : MeasurableSet {ω | OK ω k} := by
    have he : {ω | OK ω k} = (⋂ i : ℤ, ⋂ (_ : i < -(k : ℤ)), U i) ∩
      (⋂ i : ℤ, ⋂ (_ : (k : ℤ) < i), D i) := by
      ext ω
      simp [OK]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hUm i).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hDm i)
  let P := fun ω k => OK ω k ∨ ¬ ∃ m, OK ω m
  have hex (ω : Ω) : ∃ k, P ω k := by
    by_cases h : ∃ k, OK ω k
    · obtain ⟨k,hk⟩ := h; exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr h⟩
  have hPm (k : ℕ) : MeasurableSet {ω | P ω k} := by
    have he : {ω | P ω k} = {ω | OK ω k} ∪ (⋃ m, {ω | OK ω m})ᶜ := by
      ext ω
      simp [P]
    rw [he]
    exact (hOK k).union (MeasurableSet.iUnion hOK).compl
  refine ⟨fun ω => Nat.find (hex ω),measurable_find hex hPm,?_⟩
  intro ω hfw
  have hPpos : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨H,hH⟩ := hfw.exists_im_bound (z ω).re (z ω).re
  obtain ⟨k,hk⟩ := exists_nat_ge ((H+|(z ω).im|)/fullTurn)
  have hlim (t : ℝ) (ht : (f ω t).re = (z ω).re) :
      |(f ω t).im-(z ω).im| ≤ fullTurn*k := by
    have hh := hH t (by rw [ht]; exact ⟨le_rfl,le_rfl⟩)
    have hk' := (div_le_iff₀ hPpos).1 hk
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨hlo,hhi⟩ := deck_extreme_sides hfw hlim
  have hK : OK ω k := by
    refine ⟨fun i hi => (hU i ω (properLine_deck hfw i)).2 (hlo i (by exact_mod_cast hi)),
      fun i hi => (hD i ω (properLine_deck hfw i)).2 (hhi i (by exact_mod_cast hi))⟩
  have h := (Nat.find_spec (hex ω)).resolve_right (not_not_intro ⟨k,hK⟩)
  exact ⟨fun i hi => (hU i ω (properLine_deck hfw i)).1 (h.1 i hi),
    fun i hi => (hD i ω (properLine_deck hfw i)).1 (h.2 i hi)⟩

/-- At the late endpoint, independent normalization of both paths only
increases the exceptional-deck bound by the absolute relative deck shift. -/
theorem extreme_bound_shift {f b F B : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F)
    (w : ℂ) (a d : ℤ) (c : ℝ)
    (hF' : ∀ t, F t = deck a (f (t+c)+w))
    (hB' : ∀ t, B t = deck d (b (t+c)+w)) {K₀ K₁ : ℕ}
    (h₀ : (∀ i : ℤ, i < -(K₀ : ℤ) → b 0 ∈ upSet (deck i ∘ f)) ∧
      (∀ i : ℤ, (K₀ : ℤ) < i → b 0 ∈ downSet (deck i ∘ f)))
    (h₁ : (∀ i : ℤ, i < -(K₁ : ℤ) → B 0 ∈ upSet (deck i ∘ F)) ∧
      (∀ i : ℤ, (K₁ : ℤ) < i → B 0 ∈ downSet (deck i ∘ F))) :
    let K := K₀+K₁+(a-d).natAbs
    (∀ i : ℤ, i < -(K : ℤ) → b 0 ∈ upSet (deck i ∘ f) ∧ b c ∈ upSet (deck i ∘ f)) ∧
    (∀ i : ℤ, (K : ℤ) < i → b 0 ∈ downSet (deck i ∘ f) ∧ b c ∈ downSet (deck i ∘ f)) := by
  intro K
  have hle : -((a-d).natAbs : ℤ) ≤ a-d ∧ a-d ≤ ((a-d).natAbs : ℤ) := by
    rw [Int.natCast_natAbs,← abs_le]
  push_cast at hle
  have hnon : (0 : ℤ) ≤ |a-d| := abs_nonneg _
  constructor
  · intro i hi
    have hi₀ : i < -(K₀ : ℤ) := by dsimp [K] at hi; push_cast at hi; omega
    have hi₁ : i-a+d < -(K₁ : ℤ) := by dsimp [K] at hi; push_cast at hi; omega
    have hh := deck_side_shift hf hF w a d c hF' hB' (i-a+d) 0
    rw [show i-a+d+a-d = i by omega,zero_add] at hh
    exact ⟨h₀.1 i hi₀,hh.1.mp (h₁.1 _ hi₁)⟩
  · intro i hi
    have hi₀ : (K₀ : ℤ) < i := by dsimp [K] at hi; push_cast at hi; omega
    have hi₁ : (K₁ : ℤ) < i-a+d := by dsimp [K] at hi; push_cast at hi; omega
    have hh := deck_side_shift hf hF w a d c hF' hB' (i-a+d) 0
    rw [show i-a+d+a-d = i by omega,zero_add] at hh
    exact ⟨h₀.2 i hi₀,hh.2.mp (h₁.2 _ hi₁)⟩

end IGBlueprint.Lib.N29_1
