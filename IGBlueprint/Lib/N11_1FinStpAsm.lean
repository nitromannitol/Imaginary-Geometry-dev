import IGBlueprint.Lib.N11_1FinStpOne
import IGBlueprint.Lib.N11_1FinStpLift

/-! # Node 11.1, `Step`: the assembly

`step_of`: `Step` from the six parts of `N11_1FinStpDefs`. Induction on the number of separators; the coupling
is lifted to the spaces of the Markov property, and `step_one` treats the curves which land before `N`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpAsm

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne
open IGBlueprint.Lib.N11_1FinStpBase IGBlueprint.Lib.N11_1FinStpHit IGBlueprint.Lib.N11_1FinStpOne
open IGBlueprint.Lib.N11_1FinStpLift

variable {k : ℝ} {s : Twin} {a b : Stage}

/-- Without a landing the first phase is everything. -/
theorem covers_or (hk : ordinary k) (h : s.Ok k) (hL : Landing) (ha : Nice k (s.w false) a)
    (hb : Nice k (s.w true) b) (h1 : Both (first s) a b) :
    Both s a b ∨ ∃ τ σ x, Meets s a b τ σ x := by
  by_cases hM : ∃ τ σ x, Meets s a b τ σ x
  · exact Or.inr hM
  refine Or.inl ⟨fun S hS ht => ?_, fun S hS ht => ?_⟩
  · have h2 : a.track S ⊆ s.E false '' (first s).dom := by
      by_contra hh
      exact hM (hL k s hk h a b ha hb h1.1 h1.2 S hS ht hh)
    obtain ⟨r, hr, h3⟩ := h1.1 S hS h2
    refine ⟨r, hr, fun u hu => ?_⟩
    obtain ⟨z, hz, h4⟩ := h3 u hu
    exact ⟨z, first_dom hz, h4⟩
  · have h2 : b.track S ⊆ s.E true '' (first s).dom := by
      by_contra hh
      obtain ⟨τ, σ, x, h3⟩ := hL k (flip s) hk (flip_ok h) b a hb ha h1.2 h1.1 S hS ht hh
      exact hM ⟨σ, τ, x, meets_flip.1 h3⟩
    obtain ⟨r, hr, h3⟩ := h1.2 S hS h2
    refine ⟨r, hr, fun u hu => ?_⟩
    obtain ⟨z, hz, h4⟩ := h3 u hu
    exact ⟨z, first_dom hz, h4⟩

theorem ae_nice (hM : Markov) (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ p ∂coupled k w, Nice k w p.1 := by
  obtain ⟨Ω, _, _, P, _, _, X, hX, hP, hn, -⟩ := hM k w hk hw ∅ isClosed_empty
  rw [← hP]
  exact N4_6.ae_map_stage hX (hn.mono fun ω hω => hω.gen.1.1) hn

/-- **`Step` from its parts.** -/
theorem step_of (hL : Landing) (hA : Again) (hT : Tied) (hM : Markov) (hC : CoverMeas) (hF : Fibres) : Step := by
  intro h1 k s hk hs
  induction hn : s.M.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  subst hn
  intro J hJ
  have := hJ.prob
  have n0 : ∀ᵐ p ∂J, Nice k (s.w false) p.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJ.left.ae_le (ae_nice hM hk (hs.ready false)))
  have n1 : ∀ᵐ p ∂J, Nice k (s.w true) p.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJ.right.ae_le (ae_nice hM hk (hs.ready true)))
  have hf : ∀ᵐ p ∂J, Both (first s) p.1.1 p.2.1 := by
    have := h1 k (first s) hk (first_ok hs) first_ord J ⟨hJ.prob, hJ.left, hJ.right, hJ.same⟩
    exact this.mono fun p hp => ⟨covers_of_follows hp.1, covers_of_follows hp.2⟩
  suffices hmain : ∀ᵐ p ∂J, Both s p.1.1 p.2.1 by
    filter_upwards [hmain, n0, n1] with p hp h2 h3
    exact ⟨follows_of_covers hs h2 h3 hp.1, follows_of_covers hs h3 h2 hp.2⟩
  -- the lift of the coupling
  obtain ⟨F₀, hF₀, hF₀'⟩ := exists_closed hs false
  obtain ⟨F₁, hF₁, hF₁'⟩ := exists_closed hs true
  obtain ⟨O₀, hO₀, hO₀'⟩ := exists_open hs false
  obtain ⟨O₁, hO₁, hO₁'⟩ := exists_open hs true
  obtain ⟨Ω₀, _, _, P₀, _, _, X₀, hX₀, hP₀, -, hD₀⟩ := hM k (s.w false) hk (hs.ready false) F₀ hF₀
  obtain ⟨Ω₁, _, _, P₁, _, _, X₁, hX₁, hP₁, -, hD₁⟩ := hM k (s.w true) hk (hs.ready true) F₁ hF₁
  obtain ⟨J', hJp, hJ0, hJ1, hJJ⟩ := exists_lift P₀ P₁ hX₀ hX₁ J (hP₀ ▸ hJ.left) (hP₁ ▸ hJ.right)
  have hm : Measurable (Prod.map X₀ X₁) := hX₀.prodMap hX₁
  have hall : ∀ᵐ p ∂J, Nice k (s.w false) p.1.1 ∧ Nice k (s.w true) p.2.1 ∧
      s.read k false p.1.2 = s.read k true p.2.2 ∧ Both (first s) p.1.1 p.2.1 := by
    filter_upwards [n0, n1, hJ.same, hf] with p h2 h3 h4 h5
    exact ⟨h2, h3, h4, h5⟩
  have hall' := ae_of_ae_map hm.aemeasurable (hJJ.symm ▸ hall)
  have hN : ∀ N : ℕ, 0 < N → ∀ᵐ y ∂J', (∃ (τ σ : ℝ≥0) (x : ℝ), τ ≤ N ∧ σ ≤ N ∧ Meets s (X₀ y.1).1 (X₁ y.2).1 τ σ x) →
      Both s (X₀ y.1).1 (X₁ y.2).1 := by
    intro N hN0
    obtain ⟨T₀, g₀, A₀, D₀⟩ := hD₀ N hN0
    obtain ⟨T₁, g₁, A₁, D₁⟩ := hD₁ N hN0
    exact step_one' hk hs hL hF₀ hF₀' hF₁ hF₁' hO₀' hO₁' D₀ D₁ hA hT hC hF
      (fun s' h' hc => ih _ hc s' h' rfl) hX₀ hX₁ hO₀ hO₁ J' hJ0 hJ1 hall'
  have hB : ∀ᵐ y ∂J', Both s (X₀ y.1).1 (X₁ y.2).1 := by
    filter_upwards [ae_all_iff.2 fun N => ae_all_iff.2 (hN N), hall'] with y h2 h3
    rcases covers_or hk hs hL h3.1 h3.2.1 h3.2.2.2 with h4 | ⟨τ, σ, x, h4⟩
    · exact h4
    · obtain ⟨N, hN⟩ := exists_nat_ge (max τ σ)
      have hN' : max τ σ ≤ ((N + 1 : ℕ) : ℝ≥0) := hN.trans (by push_cast; exact le_add_of_nonneg_right zero_le)
      exact h2 (N + 1) N.succ_pos ⟨τ, σ, x, (le_max_left _ _).trans hN', (le_max_right _ _).trans hN', h4⟩
  -- the event is measurable
  obtain ⟨C₀, hC₀, hC₀'⟩ := hC k s hs false
  obtain ⟨C₁, hC₁, hC₁'⟩ := hC k s hs true
  have m0 : Measurable fun p : (Stage × HField) × (Stage × HField) => p.1.1 := measurable_fst.fst
  have m1 : Measurable fun p : (Stage × HField) × (Stage × HField) => p.2.1 := measurable_snd.fst
  have hCm : MeasurableSet {p : (Stage × HField) × (Stage × HField) |
      (p.1.1, p.2.1) ∈ C₀ ∧ (p.2.1, p.1.1) ∈ C₁} := ((m0.prodMk m1) hC₀).inter ((m1.prodMk m0) hC₁)
  have hCJ : ∀ᵐ p ∂J, (p.1.1, p.2.1) ∈ C₀ ∧ (p.2.1, p.1.1) ∈ C₁ := by
    rw [← hJJ]
    refine (ae_map_iff hm.aemeasurable hCm).2 ?_
    filter_upwards [hB, hall'] with y h2 h3
    exact ⟨(hC₀' _ _ h3.1.cont h3.2.1.cont h3.1.im).2 h2.1, (hC₁' _ _ h3.2.1.cont h3.1.cont h3.2.1.im).2 h2.2⟩
  filter_upwards [hCJ, n0, n1] with p h2 h3 h4
  exact ⟨(hC₀' _ _ h3.cont h4.cont h3.im).1 h2.1, (hC₁' _ _ h4.cont h3.cont h4.im).1 h2.2⟩

end IGBlueprint.Lib.N11_1FinStpAsm
