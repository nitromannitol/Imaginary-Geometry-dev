import IGBlueprint.Lib.N27_1Q4Plane

/-!
# Node 27.1, piece Q4: one kernel for the exit ray with its turn

`exists_ray_kernel`: the kernel `rayKer` reads the exit ray, with its integer turn, from the field in a window, in
every proper domain and in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode Adm)

namespace IGBlueprint.Lib.N27_1Q4

set_option linter.unusedVariables false in
/-- **One kernel reads the exit ray, with its integer turn, from the field in a window**, in every proper
domain and in the plane. -/
theorem exists_ray_kernel {p : Seed} (hp : p.good) {V O : Window} (h0 : (0 : ℂ) ∈ points V)
    (hVc : IsConnected (points V)) (hVO : insideCompactly V O) (hOc : IsConnected (points O))
    (hOb : IsCompact (closure (points O))) :
    ∃ R : Kernel (Fld O) RayPath, IsMarkovKernel R ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {γ : Ω → Ray} {X : Ω → Fld U},
        properData U m → insideCompactly O U → HasLawOn P (fun x => (γ x, X x)) (maximal p U m) →
        Given P X (fun x => rayCode (Ray.stop U V (γ x))) fun f => R (restrictField O f)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray},
        HasLawOn P h (Background.plane p.r).law → RaySample (.plane p.r) p P z θ h γ →
        Given P h (fun x => rayCode (Ray.stop ⊤ V (γ x)))
          fun f => R (restrictField O (moveField ⊤ z (θ * p.σ) f)) := by
  refine ⟨rayKer hp V O, inferInstance, fun hU hOU hl => proper_given hp h0 hVc hVO hU hOU hl, ?_⟩
  intro Ω _ P z θ h γ hl hs
  have hP : IsProbabilityMeasure P := by
    obtain ⟨-, -, hs'⟩ := hs
    obtain ⟨e, he, -⟩ := (ite_eq_left rfl ▸ hs' : ∃ e : Ω → PlaneRay, _)
    have h1 := (N27_3K8.pres hp).1
    rw [← he.2] at h1
    exact (Measure.isProbabilityMeasure_map_iff he.1).1 h1
  exact plane_given hp h0 hVc hVO hl hs

end IGBlueprint.Lib.N27_1Q4
