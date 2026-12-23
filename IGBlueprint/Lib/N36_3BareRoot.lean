import IGBlueprint.S35Targets
import IGBlueprint.Lib.N36_3BareAll
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N7_4PassChart

/-!
# Node 36.3: the restart from a bare branch to a bare branch

`bare_restart_of_pairs` with the agreement of fixed pairs of probes supplied by node 35.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {z : ℕ → ℂ}

theorem bare_restart_of_h35 (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z)
    (k : ℕ) (r : ℝ≥0) :
    ∃ (R : Type) (_ : MeasurableSpace R) (E : HField → R) (T : HField → HField)
      (Y : R → SeedList) (Φ : R → Sph → Sph),
      AEMeasurable E (Word.bare.field K) ∧ AEMeasurable T (Word.bare.field K) ∧ Measurable Y ∧
      (Word.bare.field K).map (fun h => (E h, T h)) =
        ((Word.bare.field K).map E).prod (Word.bare.field K) ∧
      (∀ᵐ e ∂(Word.bare.field K).map E, inHalf (Y e)) ∧
      ∀ᵐ h ∂Word.bare.field K,
        gapAt (radialTarget K .bare (z k) h) 1 r ∈ Ioo 0 fullTurn →
          BareCut K z h k r (T h) (Φ (E h)) (Y (E h)) ∧
            ∀ q, (radialTarget K .bare (Y (E h) q) (T h)).life = ⊤ ∧
              (radialTarget K .bare (Y (E h) q) (T h)).valid := by
  have hK4 : 4 < K := hK.1
  have hu (q : ℕ) : z q ∈ H := hz.1.1 (mem_range_self _)
  have hint (q : ℕ) := N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) (hu q)
  have hagree := fun v' hv' u' hu' (hne : u' ≠ v') =>
    (h35 K Word.bare hK4 (bare_branching K hK4) half pole (pt 0) exchange
      IGBlueprint.Lib.N7_4.stripChart_exchange).2.2.2 v' hv' u' hu' hne
  refine bare_restart_of_pairs hK hz k r fun m hm => ?_
  refine ae_pairAgree (by linarith) Word.bare 1 (hu k) (hu m) (Ne.symm hm) (hint k) (hint m) hagree
    (Or.inr fun x hx => ⟨⟨1, by show 1 < 3; omega⟩, rfl, rfl, rfl, ?_⟩)
  change fullTurn - 2 * (x - ((0 : ℝ) : ℂ)).arg ∈ Ioo 0 (2 * π)
  have h0 : 0 < x.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hx.le) fun e => ?_
    exact hx.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : x.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hx.ne')
  rw [Complex.ofReal_zero, sub_zero, fullTurn]
  constructor <;> linarith

end IGBlueprint.Lib.N36_3
