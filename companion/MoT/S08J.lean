import MoT.S08JG
import MoT.S08JH

/-!
# Piece 8j : the radial exploration

Text: `paper/parts/11-geometry.tex`, lines 331 to 420.

The exploration is `run` (`S08JDef`): the reverse disk exploration of the ray, frozen outside of a measurable good event `Γ` of probability one.
Geometry: `run_geom` (`S08JG`), from 8c, 8d, 8e, 8f. Law of the field: `run_law` (`S08JH`), from 7.9 (`S07I.field_in_disk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08 S08C S08D S08E S07I

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **8j, the radial exploration** (`11-geometry.tex`, lines 331 to 420). The reverse disk exploration from the reverse time
zero, with the chord distance of the two marks as separation, initial zero `S₀` the first collision, block ends the first collisions at or after
`S₀ + n`, and the field pinned by `ρ` in the disk at time zero, is a `Run` which satisfies the hypotheses of 8h. The field in the moving strip at
the time `t` is the pinned field in a strip chart of the component of the gap which contains the inward time `-t`. -/
theorem radial_exploration (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Ω → PlaneRay} {h : Ω → PlaneField}
    (E : InwardPair γ w P a h) {ρ : Test dWin} (hρ : ∫ z, ρ z = 1) :
    ∃ R : Run .disk Ω, R.Geom ∧ R.Law γ w P ρ ∧ ∀ᵐ ω ∂P,
      let hp := pinIn γ (rayChart (a ω) 0) ρ (h ω)
      IsLeast {t | R.sep t ω = 0} (R.stop 0 ω) ∧ (∀ t : ℝ≥0, R.sep t ω = 0 ↔ -(t : ℝ) ∈ collisions (a ω)) ∧
      R.field 0 ω = chg γ dWin (rayChart (a ω) 0) hp ∧
      ∀ g : RayGap (a ω), ∀ t : ℝ≥0, -(t : ℝ) ∈ Ioo g.1.1 g.1.2 → RayGap.IsStrip γ hp g (R.strip γ t ω) := by
  have hm : AEMeasurable h P := by simpa using E.field.meas
  have h1 := ae_ray (w := w) (pow_pos hγ.1 2) (by nlinarith [hγ.1, hγ.2]) hw hw'
  rw [← E.law] at h1
  have h2 : ∀ᵐ ω ∂P, Ray (a ω) ∧ hm.mk h ω = h ω := (ae_of_ae_map E.meas.aemeasurable h1).and (hm.ae_eq_mk.mono fun _ e => e.symm)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hin : ∀ ω ∈ Nᶜ, Ray (a ω) ∧ hm.mk h ω = h ω := fun ω hω => by_contra fun hn => hω (hN hn)
  have hG : ∀ ω ∈ Nᶜ, Ray (a ω) := fun ω hω => (hin ω hω).1
  have hP : P Nᶜᶜ = 0 := by rwa [compl_compl]
  refine ⟨run E.meas hNm.compl (fieldO γ a Nᶜ ρ (hm.mk h)), run_geom hG E.meas hNm.compl _,
    run_law hγ hw E.meas hNm.compl hG hP E hm.measurable_mk (fun ω hω => (hin ω hω).2) hρ, ?_⟩
  have h3 : ∀ᵐ ω ∂P, ω ∈ Nᶜ := hP
  filter_upwards [h3] with ω hω
  refine ⟨?_, fun t => sepO_zero_iff hG hω, ?_, fun g t ht => ?_⟩
  · show IsLeast {t | sepO a Nᶜ t ω = 0} (stopO a Nᶜ 0 ω)
    exact ⟨stopO_sep hG 0 ω, fun t ht => by rw [stopO_zero hG]; exact firstAt_le zero_le ht⟩
  · show fieldO γ a Nᶜ ρ (hm.mk h) 0 ω = _
    simp only [fieldO, hω, ite_true, NNReal.coe_zero, (hin ω hω).2]
  · have h4 := strip_eq (γ := γ) (ρ := ρ) (h := hm.mk h) E.meas hNm.compl hG hω g ht
    rwa [(hin ω hω).2] at h4

end MoT.S08J
