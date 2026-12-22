import IGBlueprint.Lib.N29_1ContactRule
import IGBlueprint.Lib.N29_1ShareAssembly

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Under the field-determination and entrance-invariance inputs the actual
conic-angle samples share no pieces and never run along one another's lifts. -/
theorem ae_no_shared_and_no_runAlong {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0)) ∧
      ∀ i j : ℤ, ∀ s t : ℝ, s < t →
        ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc s t ⊆
          range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos := by
  have hσ : 0 < p.σ := by
    have hs := Real.sqrt_pos.2 hp.1
    have hsq := Real.sq_sqrt hp.1.le
    change 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2
    rw [sub_pos]
    apply (lt_div_iff₀ hs).2
    nlinarith
  have hd : 0 < (θ 1 - θ 0)*p.σ := mul_pos (sub_pos.2 hb) hσ
  have hdr : (θ 1 - θ 0)*p.σ < p.r :=
    (lt_div_iff₀ hσ).1 ((sub_le_self _ ha).trans_lt hc)
  have hRule := ae_localRule_all_contacts hp hq hg
  filter_upwards [ae_no_sharedAny_of_all_contacts hp hq hg hF hInv hd hdr hRule,
    ae_isLine' hp hq hg] with x hno hline
  refine ⟨hno, fun i j s t hst => ?_⟩
  have hno' := fun h => hno ((sharedAny_project_decks i j).1 h)
  exact no_runAlong_reverse_of_no_sharedAny
    (properLine_of_isLine (hline 0 (θ 0) i)) (properLine_of_isLine (hline 1 (θ 1) j))
    (hline 0 (θ 0) i).1 (hline 1 (θ 1) j).1 hno' hst

end IGBlueprint.Lib.N29_1
