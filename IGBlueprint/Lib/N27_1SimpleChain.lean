import IGBlueprint.Lib.N27_1SimpleLink
import IGBlueprint.Lib.N27_1JoinPrefix

/-! Node 27.1 (board draft, igc-c2): **the reparametrization link for the cap chain states.**

`JoinPrefix.chainState_eq_prefixTo` identifies the actual chain state with the prefix curve at
the current stop, as curves rather than only as traces, for strictly increasing stops with the
tip off `0`. With `SimpleLink.inj_of_simple_prefixRaw` (injective up to pauses, no pauses by
capacity uniqueness), a simple chain state forces `η` injective up to the stop and never `0`
there. This is the parametrized link that `PrefixState.Inv` (trace only) cannot give. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace SimpleLink

/-- **A simple stopped prefix** forces `η` injective up to the stop and away from `0`. -/
theorem injOn_of_simple_prefixTo {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
    (hs : (e.prefixTo T).Simple) : InjOn e.η (Iic T) ∧ ∀ t ≤ T, e.η t ≠ 0 := by
  have he : e.prefixTo T = Curve.ofRaw (N30_1PrefixParts.prefixRaw e.η 0 T hg.2.2.1 hg.1) := by
    apply N17_2Chart.ofFun_eq
    intro u
    change pt (N30_1PrefixParts.prefixParam e.η 0 T u) = _
    unfold N30_1PrefixParts.prefixParam
    by_cases h : (u : ℝ) ≤ 0
    · simp [h]
    · simp [h]
  rw [he] at hs
  exact inj_of_simple_prefixRaw hs fun a b hab hb => StoppedRead.not_const_eta_to hg hab hb

/-- **A simple chain state** forces `η` injective up to the current stop and away from `0`. -/
theorem injOn_of_simple_chainState {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ}
    (hτ : ∀ n, τ n < τ (n + 1)) (hη0 : ∀ n, e.η (τ n) ≠ 0) {n : ℕ}
    (hs : (CapStepState.chainState e τ n).Simple) :
    InjOn e.η (Iic (τ n)) ∧ ∀ t ≤ τ n, e.η t ≠ 0 := by
  rw [JoinPrefix.chainState_eq_prefixTo hg hτ hη0 n] at hs
  exact injOn_of_simple_prefixTo (hg (τ n)) hs

/-- **All chain states simple**: `η` is injective on every prefix up to a stop, and the front at a
stop avoids every later point up to a later stop. -/
theorem stages_of_simple_chainState {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ}
    (hτ : ∀ n, τ n < τ (n + 1)) (hη0 : ∀ n, e.η (τ n) ≠ 0)
    (hs : ∀ n, (CapStepState.chainState e τ n).Simple) {s : ℝ} {n : ℕ} :
    InjOn e.η (Icc s (τ n)) ∧ ∀ t ∈ Ioc s (τ n), e.η t ∉ insert 0 (e.η '' Iic s) := by
  obtain ⟨hi, h0⟩ := injOn_of_simple_chainState hg hτ hη0 (hs n)
  refine ⟨hi.mono Icc_subset_Iic_self, fun t ht hmem => ?_⟩
  rcases hmem with h | ⟨r, hr, hrt⟩
  · exact h0 t ht.2 h
  · have hr' : r ≤ s := hr
    have := hi (show r ≤ τ n from hr'.trans (ht.1.le.trans ht.2)) ht.2 hrt
    linarith [ht.1]

/-- **All chain states simple, over the whole chain**: `η` is injective and nonzero on the union of
the prefixes up to the stops. -/
theorem injOn_of_simple_chain_all {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ}
    (hτ : ∀ n, τ n < τ (n + 1)) (hη0 : ∀ n, e.η (τ n) ≠ 0)
    (hs : ∀ n, (CapStepState.chainState e τ n).Simple) :
    InjOn e.η (⋃ n, Iic (τ n)) ∧ ∀ t ∈ ⋃ n, Iic (τ n), e.η t ≠ 0 := by
  have hmono : Monotone τ := monotone_nat_of_le_succ fun n => (hτ n).le
  refine ⟨fun a ha b hb hab => ?_, fun t ht => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    exact (injOn_of_simple_chainState hg hτ hη0 (hs (max i j))).1
      (show a ≤ τ (max i j) from (mem_Iic.1 hi).trans (hmono (le_max_left _ _)))
      (show b ≤ τ (max i j) from (mem_Iic.1 hj).trans (hmono (le_max_right _ _))) hab
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact (injOn_of_simple_chainState hg hτ hη0 (hs i)).2 t (mem_Iic.1 hi)

end SimpleLink

end IGBlueprint.Lib.N27_1
