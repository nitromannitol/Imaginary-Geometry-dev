import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N40_3FinWall

/-!
# Piece 8c, part A: almost surely the line of the ray is below its translate

The library proves the order of the lift and its translate by `2πi` for a sampled pair of rays; the pair is chosen here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08C
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_3Fin (exists_wall)

theorem below_of_above {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Above f g) : Below f g :=
  ⟨Above.down_subset hf hg h, Above.up_subset hf hg h⟩

/-- Almost surely the ray is fine and its line is below its translate by `2πi`. -/
theorem ae_ln {p : Seed} (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, N37_4Fin.Ln e := by
  have hr : 0 < p.r := r_pos hp
  have hs : 0 < p.σ := by
    have h0 : 0 < √p.q := Real.sqrt_pos.2 hp.1
    have h1 : √p.q * √p.q = p.q := Real.mul_self_sqrt hp.1.le
    show 0 < 2 / √p.q - √p.q / 2
    rw [sub_pos, div_lt_div_iff₀ two_pos h0]
    linarith
  choose S hS using fun α => exists_wall hp hk α
  have := isProb_plaw hp
  set β := p.r / p.σ / 2 with hβ
  have hpos : 0 < p.r / p.σ := div_pos hr hs
  have hγ : Measurable fun h : PlaneField => (![S 0 h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS 0).1.meas
      · exact (hS β).1.meas
  have hg : conicPair p (plaw p) ![0, β] id fun h => ![S 0 h, S β h] :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS 0).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  have hd : (![0, β] : Fin 2 → ℝ) 1 - (![0, β] : Fin 2 → ℝ) 0 ∈ Ioo 0 (p.r / p.σ) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, hβ]
    constructor <;> simp <;> linarith
  filter_upwards [N29_7Fin.ae_fine hp hk, N29_7.ae_above_tipLog hp hk hg hd] with e h1 h2
  exact ⟨h1, below_of_above h1.line (N29_2.properLine_deck h1.line 1) h2⟩

end MoT.S08C
