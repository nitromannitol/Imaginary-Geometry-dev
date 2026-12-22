import IGBlueprint.Lib.N26_3_ExitLevel
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1RayLift
import IGBlueprint.Lib.N22_1LiftTransport

/-! 26.3: exit paths of the lifted plane sequences and the record before the exit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem plane_paths {e : PlaneRay} (hg : e.generated) (hc : Continuous e.η)
    (i : ℤ) (n : ℕ) :
    Ray.code ⊤ (e.addIndex i).sequence n = e.exitPath (exhauster ⊤ n) := by
  have hW := (plane_levels.1 n).1
  have hb : Bornology.IsBounded (points (exhauster ⊤ n)) :=
    hW.2.2.1.isBounded.subset subset_closure
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hit : ∃ s, (e.addIndex i).η s ∉ points (exhauster ⊤ n) :=
    N22_1.generated_has_exit (e := e) hg hW.1 hb
  obtain ⟨h1, -⟩ := N22_1.exitRay_stopped_of_hit (e := e.addIndex i) hW.1 hc h0 hit
  show ((e.addIndex i).exitRay (exhauster ⊤ n)).prefixTo
      (((e.addIndex i).exitRay (exhauster ⊤ n)).exitTime (exhauster ⊤ n))
    = e.prefixTo (e.exitTime (exhauster ⊤ n))
  rw [h1]
  exact N26_1.prefixTo_noLift (e := e) (hg (e.exitTime (exhauster ⊤ n)))

theorem plane_prefix {e : PlaneRay} (hc : e ∈ N20_0.planeCont)
    (hg : e.generated) (t : ℝ) (n : ℕ) :
    let T := e.exitTime (exhauster ⊤ n)
    t ≤ T → ((e.noLift T).noLift t) = e.noLift t := by
  intro T htT
  have hU : ∀ u, (e.noLift T).U u = e.U (min u T) + ((-(e.index T) : ℤ) : ℝ) * fullTurn := by
    intro u
    have h := N22_1.index_spec e T
    show fracTurn (e.U T) + (e.U (min u T) - e.U T) = _
    push_cast
    linear_combination -h
  have hfr : ∀ u, u ≤ T → fracTurn ((e.noLift T).U u) = fracTurn (e.U u) := by
    intro u hu
    rw [hU u, min_eq_left hu]
    exact N22_1.liftRay_frac e _ u
  have hUeq : (fun s => fracTurn ((e.noLift T).U t) +
        ((e.noLift T).U (min s t) - (e.noLift T).U t))
      = fun s => fracTurn (e.U t) + (e.U (min s t) - e.U t) := by
    funext s
    have hst : min s t ≤ T := (min_le_right _ _).trans htT
    rw [hfr t htT, hU (min s t), hU t, min_eq_left hst, min_eq_left htT]
    ring
  have hXeq : (e.noLift T).X ∘ min t = e.X ∘ min t := by
    funext s
    show e.X (min T (min t s)) = e.X (min t s)
    rw [min_eq_right ((min_le_left _ _).trans htT)]
  have hηeq : (e.noLift T).η ∘ min t = e.η ∘ min t := by
    funext s
    show e.η (min T (min t s)) = e.η (min t s)
    rw [min_eq_right ((min_le_left _ _).trans htT)]
  unfold PlaneRay.noLift at hUeq hXeq hηeq ⊢
  simp only at hUeq hXeq hηeq ⊢
  rw [hUeq, hXeq, hηeq]

end IGBlueprint.Lib.N26_3
