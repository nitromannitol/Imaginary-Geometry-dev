import IGBlueprint.Lib.N11_1WidMes
import IGBlueprint.Lib.N11_3WidArc
import IGBlueprint.Lib.N11_3WidDefs

/-! # Node 11.3 for wider gates: the arcs of two comparable experiments

`arc_bounded'` and `arc_tight'` are `N11_3Fin.arc_bounded` and `N11_3Fin.arc_tight` for `Comparison.valid'`. The gates are
replaced by gates of the common shape `8 : 1 / min δ 1` (`N11_1Wid.tallC`). The chords and the common regions stay the
same and the excluded sets become smaller, so the shield condition passes to the new comparison; the arcs depend on
the chords only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Wid

open IGBlueprint IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_1Wid
open IGBlueprint.Lib.Wid (Hh Tall)

/-- The height of the common shape. -/
def tallOf {δ : ℝ} (hδ : 0 < δ) : Tall :=
  ⟨1 / min δ 1, (one_le_div (lt_min hδ one_pos)).2 (min_le_right _ _)⟩

theorem tallOf_mul {δ : ℝ} (hδ : 0 < δ) : @Hh (tallOf hδ) * min δ 1 = 1 :=
  one_div_mul_cancel (lt_min hδ one_pos).ne'

section shields

variable [Tall] {n N : ℕ} {B δ R : ℝ} {C D : Comparison n}

/-- The shield condition passes to the comparison with tall gates. -/
theorem tall_shields (hH : Hh * min δ 1 = 1) (hC : Comparison.valid' C N B δ) {u : Curve → Prop}
    (h : C.shieldsAll u) : (tallC C δ).shieldsAll u := fun t c a1 a2 a3 a4 => by
  obtain ⟨b1, b2⟩ := h t c a1 a2 a3 a4
  exact ⟨b1, b2.mono_right (tall_excl (hb_of hH (hC.2.2.2.1 t)) _)⟩

theorem tall_agrees (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : Comparison.valid' C N B δ)
    (hD : Comparison.valid' D N B δ) (h : C.agrees D R) : (tallC C δ).agrees (tallC D δ) R := by
  have hn : (tallC C δ).before.nearby R = C.before.nearby R := tall_nearby _ R
  refine ⟨fun i => place_tall hH hδ (hC.2.2.2.1 false) (hD.2.2.2.1 false) (h.1 i), fun t => ?_⟩
  rw [hn]; exact h.2 t

end shields

/-- **The arcs of the two chords of a comparison.** -/
theorem arc_bounded' (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ (C : Comparison n) (Z : Set Sph) (Φ : Set Curve), Comparison.valid' C N B δ → Arcs Z Φ →
      C.shieldsAll (· ∈ Φ) → Near M (arcs k C.alt.d Z Φ) (arcs k C.before.d Z Φ) := by
  let _ : Tall := tallOf hδ
  have hH : Hh * min δ 1 = 1 := tallOf_mul hδ
  obtain ⟨M, hM, h⟩ := Wid.N11_3Fin.arc_bounded k (δ / Hh) B hk (div_pos hδ Wid.Hh_pos) hB n N
  exact ⟨M, hM, fun C Z Φ hC hΦ hs => h (tallC C δ) Z Φ (tallC_valid hH hδ hC) hΦ (tall_shields hH hC hs)⟩

/-- **The arcs of two comparisons with one local experiment.** -/
theorem arc_tight' (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ (A D : Comparison n) (Z : Set Sph) (Φ : Set Curve),
      Comparison.valid' A N B δ → Comparison.valid' D N B δ → A.alt.d = D.alt.d → A.agrees D R → Arcs Z Φ →
      A.shieldsAll (· ∈ Φ) → D.shieldsAll (· ∈ Φ) → Near ε (arcs k A.before.d Z Φ) (arcs k D.before.d Z Φ) := by
  let _ : Tall := tallOf hδ
  have hH : Hh * min δ 1 = 1 := tallOf_mul hδ
  obtain ⟨R, hR, h⟩ := Wid.N11_3Fin.arc_tight k (δ / Hh) B hk (div_pos hδ Wid.Hh_pos) hB n N hn hε
  exact ⟨R, hR, fun A D Z Φ hA hD hd hAD hΦ sA sD => h (tallC A δ) (tallC D δ) Z Φ (tallC_valid hH hδ hA)
    (tallC_valid hH hδ hD) hd (tall_agrees hH hδ hA hD hAD) hΦ (tall_shields hH hA sA) (tall_shields hH hD sD)⟩

end IGBlueprint.Lib.N11_3Wid
