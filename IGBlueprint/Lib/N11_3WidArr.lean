import IGBlueprint.Lib.N11_3FinArr
import IGBlueprint.Lib.N11_3WidTrn

/-! # Node 11.3 for wider gates: arrivals

A copy of the proof in `N11_3FinArr` with the arcs of `N11_3WidTrn`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Wid

open IGBlueprint IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_1Wid

/-- **The arrivals.** -/
theorem arrivals (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ) (r : Side → ℝ)
    (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) : ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ arrivals' F k r N B δ H p M := by
  obtain ⟨p, hp, h2⟩ := N11_2Fin.n11_2 k δ B hk hd hB N r hr
  obtain ⟨M, hM, hbd⟩ := arc_bounded' k δ B hk hd hB 2 N
  have hT : F.outer.valid := hf.2.2.1
  have hn : F.outer.n ≤ N := hf.2.2.2.1
  have hΦ := arA_arcs hT F.point
  have eqn : ∀ A, arrival' F A r N B δ H → ∀ t, F.outer.complete (A.A t).d k = arcs k (A.A t).d {F.point} (ArA F.outer F.point) := by
    intro A hA t
    refine complete_arcs hk (hA.1.2.2.2.1 t).1 hT ?_ (hA.2.2.2.2.2.2.1 t)
    cases t
    · exact hA.2.2.2.1
    · exact hA.2.2.2.2.1
  have shl : ∀ A, arrival' F A r N B δ H → A.shieldsAll (· ∈ ArA F.outer F.point) := fun A hA t c a1 a2 a3 a4 =>
    hA.2.2.1 t c a1 a2 a3 ⟨a4.2.1, a4.2.2.1⟩
  have nr : ∀ A, arrival' F A r N B δ H → Near M (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k) := fun A hA => by
    have h1 := (hbd A _ _ hA.1 hΦ (shl A hA)).symm
    have e1 := eqn A hA false
    have e2 := eqn A hA true
    rw [show F.outer.complete A.before.d k = _ from e1, show F.outer.complete A.alt.d k = _ from e2]
    exact h1
  have fin : ∀ A, arrival' F A r N B δ H → IsFiniteMeasure (F.outer.complete A.alt.d k) := fun A hA =>
    ⟨(complete_le hk (hA.1.2.2.2.1 true).1 _).trans_lt ENNReal.one_lt_top⟩
  refine ⟨p, M, hp, hM, fun A => lg (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k),
    fun A => good (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k), fun A hA => ?_, fun ε hε => ?_⟩
  · have := fin A hA
    have hv := hA.1.2.2.2.1 true
    exact ⟨complete_le hk hv.1 _, fun h => h2 _ _ hv.1 hv.2.1 hT hn h, lg_spec (nr A hA)⟩
  · obtain ⟨R, hR, htt⟩ := arc_tight' k δ B hk hd hB 2 N (by norm_num) (half_pos hε)
    refine ⟨R, hR, fun A D hA hD hAD hag c hc => ?_⟩
    have := fin A hA
    have h1 := htt A D _ _ hA.1 hD.1 hAD hag hΦ (shl A hA) (shl D hD)
    have e1 := eqn A hA false
    have e2 := eqn D hD false
    have h3 : Near (ε / 2) (F.outer.complete A.before.d k) (F.outer.complete D.before.d k) := by
      rw [show F.outer.complete A.before.d k = _ from e1, show F.outer.complete D.before.d k = _ from e2]
      exact h1
    have h4 := nr D hD
    rw [← hAD] at h4
    beta_reduce at hc ⊢
    rw [← hAD] at hc ⊢
    refine (lg_close h4 h3 c hc).trans_lt ?_
    linarith

end IGBlueprint.Lib.N11_3Wid
