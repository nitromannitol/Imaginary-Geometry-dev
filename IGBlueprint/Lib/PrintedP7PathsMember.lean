import IGBlueprint.S28Graph
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N30_4FinCurStp
import IGBlueprint.Lib.N30_4FinJoiA
import IGBlueprint.Lib.PrintedP7Member

/-!
# A member of `complete_lines_paths`

The run of `PrintedP7.member_of` (one ordinary line of parameter 2 from the origin, followed to the end), with the
schedule shown to be read from the paths alone, every label followed to the end, and positive length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedP7Paths
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin N30_3Fin N30_4Fin N28_4Fin

theorem member_of :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (d : Survey 1) (P : Measure Ω) (r : SurveyRun d 1 Ω),
      d.b.U = ⊤ ∧ d.ordinary ∧ r.legal P ∧ r.geometric P ∧ r.allLabels P ∧ ∀ᵐ x ∂P, x ∈ r.positive := by
  have hk : flowing 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  have e : chi 2 = √2 / 2 := by
    show 2 / √2 - √2 / 2 = √2 / 2
    rw [Real.div_sqrt]; ring
  have hchi : -chi 2 < 0 := by rw [e]; linarith
  obtain ⟨hp, -, -, ⟨F, hF⟩, -⟩ := n28_3 2 0 0 hk hchi
  set p := Seed.flow 2 0 0 with hpd
  obtain ⟨S₀, hm₀, hs₀, -⟩ := N28_4Fin.exists_sample hp hF 0 0
  obtain ⟨S₁, hm₁, hs₁, -⟩ := N28_4Fin.exists_sample hp hF 0 π
  have hP : IsProbabilityMeasure (plaw p) := N28_4Fin.isProb_plaw hp
  have hfit : (Background.plane p.r).fits p := N29_8Prop.planeFits hp
  have hlaw : HasLawOn (plaw p) id (Background.plane p.r).law := ⟨aemeasurable_id, Measure.map_id⟩
  let d : Survey 1 := ⟨.plane p.r, p, fun _ => 0, fun _ => 0⟩
  let γ : PlaneField → Fin 1 → Ray := fun g _ => S₀ g
  let r : SurveyRun d 1 PlaneField := ⟨id, γ, fun _ _ => ⟨0, .full, false⟩⟩
  have hsam : d.samples (plaw p) r.h r.γ :=
    ⟨hp, show (2 : ℝ) < 4 by norm_num, Or.inl rfl, hfit, hP, hlaw, fun _ => hs₀,
      N28_4Fin.indep_graph measurable_id (γ := γ) (measurable_pi_iff.2 fun _ => hm₀)⟩
  have hturn : p.r / p.σ = 2 * π := by
    have hsig : p.σ = √2 / 2 := e
    have hr : p.r = π * √2 := by
      show (2 - 2 + fullTurn * 0 / lam 2 + 2) * (π / √2) = π * √2
      have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have e2 : (2 : ℝ) - 2 + fullTurn * 0 / lam 2 + 2 = 2 := by ring
      rw [e2, mul_div_assoc', div_eq_iff h2.ne']
      linear_combination -π * hs
    rw [hr, hsig]; field_simp
  have hlive : ∀ᵐ x ∂plaw p, ∀ t, Ray.live ⊤ (S₀ x) t := by
    have h := N29_11.ae_lines_of_angles (p := p) (μ := plaw p) (H := id) (δ := S₀) (ε := S₁) (φ := 0) (ψ := π)
      hp (show (2 : ℝ) < 4 by norm_num) hturn hfit hP hlaw hs₀ hs₁
      (N28_4Fin.indep_graph measurable_id (γ := fun g => ![S₀ g, S₁ g])
        (measurable_pi_iff.2 fun i => by fin_cases i <;> assumption))
      le_rfl Real.pi_pos (by linarith [Real.pi_pos])
    exact h.mono fun x hx => hx.1.1
  have hz : around d.b.U (0 : ℂ) = ⊤ := N25_6Fin.around_zero _
  have hrec : AEMeasurable (snocRun (N30_4FinCur.run0 (d := d) r.h r.γ) (fun _ => (0 : Fin 1)) fun _ => .full).Z (plaw p) := by
    refine N30_4FinJoi.aem_rec (d := d) (r := N30_4FinCur.run0 r.h r.γ) hsam ?_ aemeasurable_const aemeasurable_const
    exact aemeasurable_const' (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  have had : r.geometric (plaw p) := by
    refine ⟨aemeasurable_const, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    refine ⟨ae_of_all _ fun _ => trivial, ?_, ?_, fun t => ?_⟩
    · exact ⟨aemeasurable_const' (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl), fun _ => (0, false),
        measurable_const, ae_of_all _ fun _ => rfl⟩
    · exact ⟨hrec, fun _ => false, measurable_const, ae_of_all _ fun _ => rfl⟩
    · refine ⟨∅, @MeasurableSet.empty _ (_), ?_⟩
      filter_upwards [hlive] with x hx
      refine iff_of_false (fun h => h ?_) (notMem_empty x)
      show Ray.live (around d.b.U (0 : ℂ)) (S₀ x) t
      rw [hz]; exact hx t
  refine ⟨PlaneField, inferInstance, d, plaw p, r, rfl, rfl, ⟨hsam, Or.inl had⟩, had, ?_, ?_⟩
  · exact ae_of_all _ fun _ i => ⟨0, Subsingleton.elim _ _, rfl⟩
  · exact ae_of_all _ fun _ => ⟨0, fun h => RayCut.noConfusion h⟩

end IGBlueprint.Lib.PrintedP7Paths

namespace IGBlueprint.PrintedIV
open IGBlueprint

/-- **A member**: one ordinary line from the origin of the plane, followed to the end. -/
theorem complete_lines_paths_member :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (d : Survey 1) (P : Measure Ω) (r : SurveyRun d 1 Ω),
      d.b.U = ⊤ ∧ d.ordinary ∧ r.legal P ∧ r.geometric P ∧ r.allLabels P ∧ ∀ᵐ x ∂P, x ∈ r.positive :=
  IGBlueprint.Lib.PrintedP7Paths.member_of

end IGBlueprint.PrintedIV
