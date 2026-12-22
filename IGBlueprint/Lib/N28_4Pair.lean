import IGBlueprint.Lib.N28_4Clean
import IGBlueprint.Lib.N28_4PathLimit

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 28.4: the pair law from no split, no crossing and polarity, and the whole case
`k ≤ 8/3` from polarity alone. -/

namespace IGBlueprint.Lib.N28_4

/-- Matched stretches up to every later time give a common tail. -/
theorem tail_of_long (k θ : ℝ) (hk : flowing k)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η) :
    PairAE k θ fun z w X Y =>
      let a := Passage.ray ⊤ z X k θ
      let b := Passage.ray ⊤ w Y k θ
      a.shared b →
      (∀ s t, a.sameOut b s t → ∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I,
        T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v) →
      (Ray.limitPath ⊤ z X).sameTail (Ray.limitPath ⊤ w Y) := by
  intro Ω _ b P h hb hu hp hh z w X Y hzw hX hY
  filter_upwards [ae_pair_rep k θ hk hpol b P h hb hu hp hh z w X Y hzw hX hY] with x h5
  obtain ⟨g, f, R⟩ := h5
  dsimp only
  intro hsh h3
  obtain ⟨s, -, t, -, hso⟩ := hsh
  have hlong : ∀ T, ∃ u v, T ≤ u ∧
      Match (Passage.ray ⊤ z (X x) k θ) (Passage.ray ⊤ w (Y x) k θ) s t u v := by
    intro T
    obtain ⟨u, -, v, -, hTu, hsu, htv, hpiece⟩ := h3 s t hso T (R.tamea.all ▸ mem_univ _)
    exact ⟨u, v, hTu, match_of_piece R.tamea R.tameb hsu htv hpiece⟩
  rw [R.left, R.right]
  exact sameTail_of_long R.tamea R.tameb R.contg R.conth R.sigg R.sigh R.g1 R.h1 hlong

/-- The pair law, given polarity of points, no split and no crossing. -/
theorem pairLaw_of (k θ : ℝ) (hk : flowing k)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η)
    (hns : PairAE k θ fun z w X Y =>
      let a := Passage.ray ⊤ z X k θ
      let b := Passage.ray ⊤ w Y k θ
      ∀ s t, a.sameOut b s t → ∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I,
        T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v)
    (hnc : PairAE k θ fun z w X Y =>
      (Passage.ray ⊤ z X k θ).crossPairs (Passage.ray ⊤ w Y k θ) = ∅) :
    PairLaw k θ := by
  intro Ω _ b P h hb hu hp hh z w X Y hzw hX hY
  have hclean : ∀ᵐ x ∂P, k ≤ 8/3 →
      (Ray.limitPath ⊤ z (X x)).sameTail (Ray.limitPath ⊤ w (Y x)) →
      (Ray.limitPath ⊤ z (X x)).cleanJoin (Ray.limitPath ⊤ w (Y x)) := by
    by_cases h83 : k ≤ 8/3
    · filter_upwards [clean_merger k θ hk h83 hpol b P h hb hu hp hh z w X Y hzw hX hY]
        with x hx _ using hx
    · exact ae_of_all _ fun _ h => (h83 h).elim
  filter_upwards [path_limit hk hu hX, path_limit hk hu hY,
    hns b P h hb hu hp hh z w X Y hzw hX hY, hnc b P h hb hu hp hh z w X Y hzw hX hY,
    tail_of_long k θ hk hpol b P h hb hu hp hh z w X Y hzw hX hY,
    least_merger k θ hk hpol b P h hb hu hp hh z w X Y hzw hX hY, hclean]
    with x h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun hsh => h5 hsh h3, fun ht => ?_⟩
  exact ⟨h1.1, h2.1, h1.2, h2.2, h4, h6 ht, fun h83 => h7 h83 ht⟩

/-- **The pair law for `k ≤ 8/3`**, given polarity of points. -/
theorem pairLaw_low (k θ : ℝ) (hk : flowing k) (h83 : k ≤ 8/3)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η) :
    PairLaw k θ :=
  pairLaw_of k θ hk hpol (no_split_simple k θ hk h83) (no_cross_simple k θ hk h83)

end IGBlueprint.Lib.N28_4
