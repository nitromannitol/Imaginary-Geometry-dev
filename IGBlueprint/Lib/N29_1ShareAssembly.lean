import IGBlueprint.Lib.N29_1SharedTail
import IGBlueprint.Lib.N29_1TailBank

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The two actual conic-angle samples have no shared projected piece once all
their lifted contacts satisfy the full local rule. The no-common-tail proof uses
the existing stationary entrance-law and normalized-field recovery theorem. -/
theorem ae_no_sharedAny_of_all_contacts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hd : 0 < (θ 1 - θ 0) * p.σ) (hdr : (θ 1 - θ 0) * p.σ < p.r)
    (hRule : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (G : Fld O), LocalRule p.q (fun _ => univ) G
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t) :
    ∀ᵐ x ∂P, ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0) := by
  let Y := fun (k : Fin 2) ω => reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h ω))
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (ae_logProps hp hq)
  have hFQ := ae_planeVersion_of_property hp hF hQ
  have hY (k : Fin 2) : ∀ᵐ ω ∂P, (F (Y k ω)).generated ∧ LogProps (F (Y k ω)) := by
    have hl := RaySample.hasLaw_reduced hp (hg.2.2.2.1 k)
    apply ae_of_ae_map (p := fun y => (F y).generated ∧ LogProps (F y)) hl.1
    rwa [hl.2]
  filter_upwards [hY 0, hY 1, ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF, ae_isLine' hp hq hg,
    ae_no_common_tail_of_angle_samples hp hg hF hInv hd hdr, hRule] with x he hf ha hb hline ht hR
  obtain ⟨i, -, hγ⟩ := ha
  obtain ⟨j, -, hδ⟩ := hb
  let e := F (Y 0 x)
  let f := F (Y 1 x)
  have hExpA (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 0) p (θ 0) m).pos r) = e.η r := by
    rw [hγ, exp_logLine he.2 i m p (θ 0) r, atPoint_sequence he.2.toTipProps i r]
  have hExpB (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) m).pos r) = f.η r := by
    rw [hδ, exp_logLine hf.2 j m p (θ 1) r, atPoint_sequence hf.2.toTipProps j r]
  intro hshared
  exact ht (common_tail_of_projected_shared he.1 hf.1 he.2.infty hf.2.infty
    (fun i j => ⟨hline 0 (θ 0) i, hline 1 (θ 1) j⟩) hExpA hExpB hR hshared)

end IGBlueprint.Lib.N29_1
