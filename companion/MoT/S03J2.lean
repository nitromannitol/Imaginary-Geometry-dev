import MoT.S03J2A
import MoT.S03J2D

/-!
# 3.J2 and 3.J3 (`05-field.tex` 521-524 and 493-506)

* `dirichlet_edge` (3.J2): local equivalence at a Dirichlet edge, clause (3) of `Anc.anc_3_text_equiv`;
* `all_auto` (3.J3): from almost every automorphism of `ℍ`, `𝔻` or the strip to every one. 3.J3 uses `S03A4.area_chart` (3.A4a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J2

open MoT.Anc MoT.Sk03

/-- **3.J2, local equivalence at a Dirichlet edge** (05-field 521-524 "for Dirichlet edges the difference of the two local means must vanish
along the common edge"). `Z` is the zero boundary field of a half-disk, `T` is independent of `Z`, `u(T)` is smooth up to the diameter and
zero on it. On a smaller concentric half-disk the joint laws of `(T, Z + u(T))` and `(T, Z)` are equivalent. -/
theorem dirichlet_edge (Ω E : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace E) (P : Measure Ω) (T : Ω → E) (u : E → ℂ → ℝ)
    (r' r : ℝ) (hr : r' < r) (hT : AEMeasurable T P) (x : ℝ) (Z : Ω → Fld (halfBallW x r)) (hZ : GFF P Z (fun _ => 0))
    (hi : IndepFun Z T P) (hu : ∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (h0 : ∀ (t : E) (y : ℝ), |y - x| < r → u t y = 0) (hm : Measurable fun t => regular (halfBallW x r) (u t)) :
    EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u (T ω)))))
      (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω))) :=
  edge_aux hr hT hZ hi hu h0 hm

/-- **3.J3, all automorphic charts at once** (05-field 493-506). There is no law on the fields here. The automorphisms `ψ_g` of `ℍ`, `𝔻` or
the strip are a measurable family with a measure `ν`; a rule `R` which reads a good field from its area in `ν`-almost every chart gives a
rule `R'` which reads it in EVERY chart. -/
theorem all_auto {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (hU : U = hWin ∨ U = dWin ∨ U = stripWin) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν) (ψ : Γ → ℂ → ℂ),
      (∀ g, Conf (ψ g) U U) ∧ (∀ z ∈ points U, Measurable fun g => ψ g z) ∧
      ∀ R : Measure ℂ → Fld U, Measurable R → ∃ R' : Measure ℂ → Fld U, Measurable R' ∧
        ∀ h : Fld U, AreaGood γ h → (∀ᵐ g ∂ν, R (qArea γ (chg γ U (ψ g) h)) = chg γ U (ψ g) h) →
          ∀ ψ' : ℂ → ℂ, ConfOnto ψ' U U → R' (qArea γ (chg γ U ψ' h)) = chg γ U ψ' h := by
  obtain ⟨Φ, hΦ⟩ := exists_chart U hU
  exact ⟨Grp, inferInstance, haarG, inferInstance, act Φ U, fun g => (act_onto hΦ g).conf, fun z hz => measurable_act_one hΦ hz,
    fun R hR => auto_aux hγ hΦ R hR⟩

end MoT.S03J2
