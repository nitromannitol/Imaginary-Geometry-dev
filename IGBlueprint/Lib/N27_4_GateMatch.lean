import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N37_3

/-! A plain word at a thin launch matches the opening launch (Node 27.4, card 188). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem gate_match {N : Nest} (hN : N.valid) {k δ r : ℝ}
    {w : Word} (hw : PlainWord k δ w) (hs : N.outer.flat ⊆ Ioo (-δ) δ)
    {X : Launch} (hx : ThinLaunch N r X) :
    (N4_6.idLaunch w).matchesOn N k X := by
  obtain ⟨xv, xw, -, xa⟩ := hx
  obtain ⟨-, x0, -, -, -, -, -, -, xm, -⟩ := xv
  intro t ht
  have htf : t ∈ N.outer.flat := ⟨ht.1.le, ht.2.le⟩
  have h0f : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hX0 : X.wall 0 = 0 := by
    change (value (X.embed (pt ((0 : ℝ) : ℂ)))).re = 0
    rw [Complex.ofReal_zero, x0]
    rfl
  have hA : (N4_6.idLaunch w).wall t = t := rfl
  have hbm : ∀ u : ℝ, u ∈ Word.bare.marks ↔ u = 0 := fun u =>
    ⟨fun h => by
      rcases h with h | ⟨i, -⟩ | ⟨i, -⟩
      · exact h
      · exact absurd i.2 (Nat.not_lt_zero _)
      · exact absurd i.2 (Nat.not_lt_zero _), fun h => Or.inl h⟩
  have hbh : ∀ u : ℝ, Word.bare.heights k u = if u < 0 then -lam k else lam k := fun u => by
    have h1 : ∀ q : Finset (Fin Word.bare.left.length), ∑ i ∈ q, Word.bare.ρL i = 0 :=
      fun q => Finset.sum_eq_zero fun i _ => absurd i.2 (Nat.not_lt_zero _)
    have h2 : ∀ q : Finset (Fin Word.bare.right.length), ∑ i ∈ q, Word.bare.ρR i = 0 :=
      fun q => Finset.sum_eq_zero fun i _ => absurd i.2 (Nat.not_lt_zero _)
    unfold Word.heights InteractingSLE.forceBoundaryData
    simp only [h1, h2, add_zero, mul_one]
    rfl
  have harg : Tendsto X.arg (𝓝[points N.outer.inside] (t : ℂ)) (𝓝 0) :=
    (xa t ht).mono_left (nhdsWithin_mono _ (N37_3.inside_le_hWin hN.2.2.1))
  refine ⟨?_, ⟨0, tendsto_const_nhds, harg⟩, fun hnm => ?_⟩
  · rw [hA, xw, hbm]
    by_cases h0 : t = 0
    · subst h0
      exact ⟨fun _ => hX0, fun _ => Or.inl rfl⟩
    · refine ⟨fun h => absurd h (hw.2 t (hs htf) h0).1, fun h => absurd ?_ h0⟩
      exact xm.injOn htf h0f (h.trans hX0.symm)
  · rw [hA] at hnm ⊢
    have h0 : t ≠ 0 := fun h => hnm (by rw [h]; exact Or.inl rfl)
    have h1 : X.wall t < 0 ↔ t < 0 := by
      have h2 := xm.lt_iff_lt htf h0f
      rwa [hX0] at h2
    rw [xw, hbh, show (N4_6.idLaunch w).word = w from rfl, (hw.2 t (hs htf) h0).2]
    by_cases h2 : t < 0
    · rw [if_pos h2, if_pos (h1.2 h2)]
    · rw [if_neg h2, if_neg fun h => h2 (h1.1 h)]

end IGBlueprint.Lib.N27_4
