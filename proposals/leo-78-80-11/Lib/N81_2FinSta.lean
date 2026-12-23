import IGBlueprint.Lib.N81_2FinRay
import IGBlueprint.Lib.N81_2FinRet

/-!
# Node 81.2, `StubStatistic` from 77.2

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 7383 to 7444), text and names unchanged; what the library has already is left out.
-/

section StubRoot

set_option autoImplicit false
noncomputable section Nc_StubRoot

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812I

open IGBlueprint IGBlueprint.AnnularCut

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

theorem stubStatistic (h772 : T77_2) : StubStatistic := by
  intro p hp l
  refine ⟨IGBlueprint.Piece.stubStat (AnnularCut.γ p), IGBlueprint.Piece.measurable_stubStat _,
    fun β => ?_, fun j P hP => ?_⟩
  · have hq : 0 < p.q ∧ p.q < 4 := hp.1
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq.1
    have hlam : lam p.q = π/Real.sqrt p.q := rfl
    have hρ2 : p.ρ+2 = p.r*Real.sqrt p.q/π := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [hlam]
      field_simp
      ring
    have hρ : -2 < p.ρ := by
      have h1 : 0 < p.r*Real.sqrt p.q/π := div_pos (mul_pos hr hsq) Real.pi_pos
      linarith
    have e : -(AnnularCut.γ p)*(2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2)) = β := by
      have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.1.le
      have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
      have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      have hr' : p.r ≠ 0 := hr.ne'
      unfold AnnularCut.γ fullTurn
      rw [hρ2]
      field_simp
      linear_combination (-β)*h1
    have hae : ∀ᵐ a ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q),
        IGBlueprint.Piece.stubStat (AnnularCut.γ p) (a.prefixTo (-(l : ℝ))) = β := by
      filter_upwards [IGBlueprint.Lib.N38_6Fin.wp_reg (-β/Real.sqrt p.q) hq.1 hρ,
        IGBlueprint.Piece.ray_end (-β/Real.sqrt p.q) hq.1 hρ] with a ⟨hg, ht, hne⟩ ⟨θ, hθ, hlim⟩
      have h2 := hlim.const_mul (-(AnnularCut.γ p))
      rw [e] at h2
      exact IGBlueprint.Piece.stub_value _ _ hg ht hne hθ (h2.congr fun r => (mul_div_assoc _ _ _).symm)
    exact (ae_map_iff (IGBlueprint.Piece.aemeasurable_stub _ hq.1 hρ _)
      (IGBlueprint.Piece.measurable_stubStat _ (measurableSet_singleton β))).2 hae
  · filter_upwards [(h772 p P hp hP.1 false).1, hP.1.2.1, hP.2] with x hx hpr hw
    obtain ⟨θ, hθ, h0, -⟩ := hw.1
    have hfacts := IGBlueprint.Piece.ray_facts hpr.1 hx.1 hθ
    have hpath : (coordinateRay x.1).path = x.1 := hx.1.1
    have hθ' : (coordinateRay x.1).path.argLift θ := by rw [hpath]; exact hθ
    refine IGBlueprint.Piece.stub_value _ _ hx.1.2.1 hfacts.1 hfacts.2 hθ' ?_
    rw [hpath]; exact h0

end IGBlueprint.Root812I


end Nc_StubRoot
end StubRoot
