import IGBlueprint.S29LiftsData

/-! 34.4 `walk_cells`: a lifted line and a nontrivial vertical turn of it share no tail, although
for `k > 8/3` they may touch. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- The heights of a lifted line over one vertical are bounded. -/
lemma line_im_bdd (a : Passage) (ha : a.line) (x : ℝ) :
    ∃ M : ℝ, ∀ s, (a.pos s).re = x → (a.pos s).im ≤ M ∧ -M ≤ (a.pos s).im := by
  obtain ⟨-, hc, -, hlo, hhi⟩ := ha
  obtain ⟨T₁, h1⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot x))
  obtain ⟨T₂, h2⟩ := eventually_atTop.1 (hhi.eventually (eventually_gt_atTop x))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T₁) (b := T₂)).exists_bound_of_continuousOn
    (f := fun s => (a.pos s).im) (Complex.continuous_im.comp hc).continuousOn
  refine ⟨M, fun s hs => ?_⟩
  have hs1 : T₁ ≤ s := by
    by_contra h
    have := h1 s (le_of_lt (not_le.1 h))
    simp only [Function.comp_apply, hs] at this
    exact lt_irrefl _ this
  have hs2 : s ≤ T₂ := by
    by_contra h
    have := h2 s (le_of_lt (not_le.1 h))
    simp only [Function.comp_apply, hs] at this
    exact lt_irrefl _ this
  have := abs_le.1 (Real.norm_eq_abs _ ▸ hM s ⟨hs1, hs2⟩)
  exact ⟨this.2, this.1⟩

/-- A self-map of the line's parameters which turns by a fixed nonzero height on an invariant set
does not exist. -/
lemma no_turn (a : Passage) (ha : a.line) (S : Set ℝ) (g : ℝ → ℝ) (hg : MapsTo g S S)
    (s0 : ℝ) (hs0 : s0 ∈ S) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ s ∈ S, a.pos (g s) = a.pos s + (c : ℂ) * I) : False := by
  have hit : ∀ m : ℕ, g^[m] s0 ∈ S ∧ a.pos (g^[m] s0) = a.pos s0 + ((m * c : ℝ) : ℂ) * I := by
    intro m
    induction m with
    | zero => exact ⟨hs0, by simp⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hg ih.1, ?_⟩
      rw [h _ ih.1, ih.2]
      push_cast
      ring
  obtain ⟨M, hM⟩ := line_im_bdd a ha (a.pos s0).re
  obtain ⟨m, hm⟩ := exists_nat_gt ((M + |(a.pos s0).im|) / |c|)
  have h1 := (hit m).2
  have hre : (a.pos (g^[m] s0)).re = (a.pos s0).re := by
    rw [h1]
    simp
  have him : (a.pos (g^[m] s0)).im = (a.pos s0).im + m * c := by
    rw [h1]
    simp
  obtain ⟨hu, hl⟩ := hM _ hre
  rw [him] at hu hl
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [div_lt_iff₀ hc'] at hm
  have h2 : |(m : ℝ) * c| ≤ M + |(a.pos s0).im| := by
    rw [abs_le]
    have h3 := le_abs_self (a.pos s0).im
    have h4 := neg_abs_le (a.pos s0).im
    constructor <;> linarith
  rw [abs_mul, Nat.abs_cast] at h2
  linarith

/-- Two parametrizations of tails of one line, differing by a vertical turn: the turn is zero. -/
theorem shared_tail (a : Passage) (ha : a.line) (V : Set ℝ) (hV : V.Nonempty) (τ₁ τ₂ : ℝ → ℝ)
    (t₁ t₂ : ℝ) (h1 : BijOn τ₁ V (Ici t₁)) (h2 : BijOn τ₂ V (Ici t₂)) (c : ℝ)
    (h : ∀ v ∈ V, a.pos (τ₂ v) = a.pos (τ₁ v) + (c : ℂ) * I) : c = 0 := by
  by_contra hc
  haveI : Nonempty ℝ := ⟨0⟩
  have key : ∀ (σ₁ σ₂ : ℝ → ℝ) (u₁ u₂ : ℝ), BijOn σ₁ V (Ici u₁) → BijOn σ₂ V (Ici u₂) →
      u₁ ≤ u₂ → ∀ d : ℝ, d ≠ 0 → (∀ v ∈ V, a.pos (σ₂ v) = a.pos (σ₁ v) + (d : ℂ) * I) →
      False := by
    intro σ₁ σ₂ u₁ u₂ b1 b2 hle d hd hh
    have hinv := b1.invOn_invFunOn
    have hsur := b1.surjOn.mapsTo_invFunOn
    refine no_turn a ha (Ici u₁) (fun s => σ₂ (Function.invFunOn σ₁ V s)) ?_ u₁
      self_mem_Ici d hd ?_
    · intro s hs
      exact mem_Ici.2 (hle.trans (b2.mapsTo (hsur hs)))
    · intro s hs
      rw [hh _ (hsur hs), hinv.2 hs]
  rcases le_total t₁ t₂ with hle | hle
  · exact key τ₁ τ₂ t₁ t₂ h1 h2 hle c hc h
  · refine key τ₂ τ₁ t₂ t₁ h2 h1 hle (-c) (neg_ne_zero.2 hc) fun v hv => ?_
    rw [h v hv]
    push_cast
    ring

end IGBlueprint.Lib.N34_4
