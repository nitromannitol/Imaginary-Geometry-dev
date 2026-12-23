import IGBlueprint.Lib.N11_1WidMes

/-! # Node 11.1 for wider gates

`n11_1_wide`: node 11.1 with `Gate.clear'` for `Gate.clear`. The gates are replaced by gates of the common shape
`8 : 1 / min δ 1`, and the proof of `N11_1Rep.n11_1_rep` is repeated for this shape in
`Wid.N11_1Rep.n11_1_rep`. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N11_1Wid

open IGBlueprint
open IGBlueprint.Lib.Wid (Hh Tall)

/-- **Node 11.1 for wider gates.** -/
theorem n11_1_wide (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) : Wide k δ B n N := by
  have h0 : 0 < min δ 1 := lt_min hd one_pos
  letI : Tall := ⟨1 / min δ 1, (one_le_div h0).2 (min_le_right _ _)⟩
  have hH : Hh * min δ 1 = 1 := one_div_mul_cancel h0.ne'
  have hH0 : 0 < Hh := Wid.Hh_pos
  obtain ⟨M, g, ok, m, hM, h1, h2⟩ := Wid.N11_1Rep.n11_1_rep k (δ / Hh) B hk (div_pos hd hH0) hB n N
  refine ⟨M, fun C => g (tallC C δ), fun C => ok (tallC C δ), fun C => m (tallC C δ), hM, fun C hC => ?_,
    fun ε hε => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 _ (tallC_valid hH hd hC)
    have e := fun t => tall_law hH hd hC hk t
    rw [e, e] at a1
    rw [e] at a4
    exact ⟨a1, tall_means hH hd hC hk a2, a3, a4, a5⟩
  · obtain ⟨R, hR, h3⟩ := h2 ε hε
    refine ⟨R, hR, fun C hC c hc => ?_⟩
    have hn : (tallC C δ).before.nearby R = C.before.nearby R := tall_nearby _ R
    obtain ⟨a1, a2⟩ := h3 _ (tallC_valid hH hd hC) c hc
    rw [hn] at a1 a2
    refine ⟨a1, fun E hE ha e he ho hb => a2 _ (tallC_valid hH hd hE) ⟨fun i => ?_, fun t => ?_⟩ e he ho hb⟩
    · exact place_tall hH hd (hC.2.2.2.1 false) (hE.2.2.2.1 false) (ha.1 i)
    · rw [hn]; exact ha.2 t

/-- The new statement contains the present one. -/
theorem Wide.present {k δ B : ℝ} {n N : ℕ} (h : Wide k δ B n N) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      N11_1Rep.bankMeans C k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, N11_1Rep.bankMatch k (C.before.nearby R) (C.A t) (E.A t) c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε := by
  obtain ⟨M, g, ok, m, hM, h1, h2⟩ := h
  refine ⟨M, g, ok, m, hM, fun C hC => h1 C (Comparison.valid.wide hC), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  refine ⟨R, hR, fun C hC c hc => ⟨(h3 C (Comparison.valid.wide hC) c hc).1, fun E hE => ?_⟩⟩
  exact (h3 C (Comparison.valid.wide hC) c hc).2 E (Comparison.valid.wide hE)

end IGBlueprint.Lib.N11_1Wid
