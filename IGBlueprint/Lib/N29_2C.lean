import IGBlueprint.Lib.N29_2
import IGBlueprint.Lib.N29_2B
import IGBlueprint.S24Order

/-!
# Node 29.2: deterministic order and its assembly

* `mixing_zero_one`, `mixing_zero_one_ae`: under a mixing map (24.4) an invariant event, exactly
  or up to null sets, has probability `0` or `1`. This is "the order is deterministic by dilation
  ergodicity".
* `order_assembly`: for selected lines `L φ` at every real angle on one probability space, if any
  two distinct angles give strictly ordered lines almost surely, the order between two angles is
  deterministic, invariant under a common angle shift, and `L 0 < L T` with `T > 0`, and the set of
  increasing differences is Borel, then every positive difference is increasing. This is the
  argument of the printed proof of 29.2 (IG.tex 12193-12215), with `Half.eq_Ioi` (card 02) for
  the real-analysis step.
* `between_of_order`: the resulting betweenness `L θ < L θ' < L (θ + T)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_2

open IGBlueprint IGBlueprint.Lib.N29_1

/-! ### Zero-one law for a mixing map -/

theorem real_eq_zero_or_one {x : ℝ} (h : x = x * x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by linarith [h]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem prob_zero_or_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (h : P.real E = 0 ∨ P.real E = 1) : P E = 0 ∨ P E = 1 := by
  rcases h with h | h
  · left
    rwa [measureReal_eq_zero_iff] at h
  · right
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h

/-- **Zero-one law**, exact invariance. -/
theorem mixing_zero_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Ω} (hT : Mixing P T) {E : Set Ω} (hE : MeasurableSet E) (hinv : T ⁻¹' E = E) :
    P E = 0 ∨ P E = 1 := by
  have hit : ∀ n : ℕ, (T^[n]) ⁻¹' E = E := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, preimage_comp, ih, hinv]
  have hlim := hT.2 E E hE hE
  simp only [hit, inter_self] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  exact prob_zero_or_one (real_eq_zero_or_one this)

/-- **Zero-one law**, invariance up to null sets, for a measurable measure-preserving map. -/
theorem mixing_zero_one_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Mixing P T) (hTm : Measurable T) {E : Set Ω}
    (hE : MeasurableSet E) (hinv : T ⁻¹' E =ᵐ[P] E) : P E = 0 ∨ P E = 1 := by
  have hmp : MeasurePreserving T P P := ⟨hTm, hT.1.2⟩
  have hit : ∀ n : ℕ, (T^[n]) ⁻¹' E =ᵐ[P] E := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact (hmp.quasiMeasurePreserving.preimage_ae_eq ih).trans hinv
  have hlim := hT.2 E E hE hE
  have hconst : ∀ n : ℕ, P.real (E ∩ (T^[n]) ⁻¹' E) = P.real E := by
    intro n
    rw [measureReal_def, measureReal_def, measure_congr (EventuallyEq.inter (ae_eq_refl E) (hit n)),
      inter_self]
  simp only [hconst] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  exact prob_zero_or_one (real_eq_zero_or_one this)

/-! ### Assembly of the order -/

section Assembly

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (L : ℝ → Ω → ℝ → ℂ)

/-- The increasing differences. -/
def incSet (P : Measure Ω) : Set ℝ := {d | ∀ᵐ x ∂P, Lt (L 0 x) (L d x)}

theorem exists_of_ae {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) : ∃ x, p x := h.exists

/-- **The assembly of the order** (printed proof of 29.2). -/
theorem order_assembly {T : ℝ} (hT : 0 < T)
    (hprop : ∀ φ, ∀ᵐ x ∂P, ProperLine (L φ x))
    (htot : ∀ φ ψ, φ ≠ ψ → ∀ᵐ x ∂P, Lt (L φ x) (L ψ x) ∨ Lt (L ψ x) (L φ x))
    (hdet : ∀ φ ψ, (∀ᵐ x ∂P, Lt (L φ x) (L ψ x)) ∨ (∀ᵐ x ∂P, ¬ Lt (L φ x) (L ψ x)))
    (hshift : ∀ φ ψ c, (∀ᵐ x ∂P, Lt (L φ x) (L ψ x)) →
      ∀ᵐ x ∂P, Lt (L (φ + c) x) (L (ψ + c) x))
    (hper : ∀ᵐ x ∂P, Lt (L 0 x) (L T x))
    (hmeas : MeasurableSet (incSet L P)) :
    ∀ d > 0, ∀ φ, ∀ᵐ x ∂P, Lt (L φ x) (L (φ + d) x) := by
  have hHalf : Half (incSet L P) := by
    refine ⟨fun a ha b hb => ?_, fun h0 => ?_, fun a ha0 => ⟨fun ha hna => ?_, fun hna => ?_⟩⟩
    · -- additivity
      have hb' := hshift 0 b a hb
      filter_upwards [ha, hb', hprop 0, hprop a] with x h1 h2 hp0 hpa
      rw [zero_add, add_comm b a] at h2
      exact Lt.trans hp0 hpa h1 h2
    · -- zero is not increasing
      obtain ⟨x, hx⟩ := exists_of_ae h0
      exact Lt.irrefl _ hx
    · -- `a` and `-a` cannot both be increasing
      have ha : ∀ᵐ x ∂P, Lt (L 0 x) (L a x) := ha
      have h' := hshift 0 (-a) a hna
      obtain ⟨x, h1, h2, hp0, hpa⟩ := exists_of_ae (ha.and (h'.and ((hprop 0).and (hprop a))))
      rw [zero_add, neg_add_cancel] at h2
      exact Lt.asymm hp0 hpa h1 h2
    · -- if `-a` is not increasing then `a` is
      rcases hdet a 0 with h | h
      · exfalso
        apply hna
        have := hshift a 0 (-a) h
        simp only [add_neg_cancel, zero_add] at this
        exact this
      · show ∀ᵐ x ∂P, Lt (L 0 x) (L a x)
        filter_upwards [htot 0 a (Ne.symm ha0), h] with x h1 h2
        exact h1.resolve_right h2
  have hA := Half.eq_Ioi hHalf hmeas hT hper
  intro d hd φ
  have hdA : d ∈ incSet L P := by rw [hA]; exact hd
  have := hshift 0 d φ hdA
  simpa only [zero_add, add_comm d φ] using this

omit [IsProbabilityMeasure P] in
/-- **Betweenness from the order.** -/
theorem between_of_order {T : ℝ} (hprop : ∀ φ, ∀ᵐ x ∂P, ProperLine (L φ x))
    (hinc : ∀ d > 0, ∀ φ, ∀ᵐ x ∂P, Lt (L φ x) (L (φ + d) x)) {θ θ' : ℝ}
    (hd : θ' - θ ∈ Ioo 0 T) :
    ∀ᵐ x ∂P, range (L θ' x) ⊆ closure (upSet (L θ x)) ∩ closure (downSet (L (θ + T) x)) := by
  have h1 := hinc (θ' - θ) hd.1 θ
  have h2 := hinc (θ + T - θ') (by linarith [hd.2]) θ'
  filter_upwards [h1, h2, hprop θ', hprop (θ + T)] with x h1 h2 hp' hpT
  rw [add_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  exact between_of_above hp' hpT h1.1 h2.1

end Assembly

end IGBlueprint.Lib.N29_2
