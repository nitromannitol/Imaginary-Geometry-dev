import IGBlueprint.Lib.N22_1Maximal
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2

theorem measurable_mod_part {U O : Window} {r : ℝ} (hr : 0<r) (hO : O≤U) (hU : (points U).Nonempty) :
    Measurable (fun g : ModField U r=>g.part O) := by
  obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hU
  exact (show Measurable (reduceField (U:=O) r) from fun _ h=>h).comp
    ((measurable_restrictField hO).comp (measurable_rep_window hr hφ))

/-- The local quotient graphs combine to a Borel graph of the countable
maximal code over the entire quotient field. -/
theorem maximal_graph_of_local {p : Seed} {U : Window} (hp : p.good) (hU : (points U).Nonempty)
    {V : ℕ→Window} (hV : ∀ n,V n≤U) {J : Measure ((ℕ→PlaneRay)×Fld U)}
    (μ : ℕ→Measure (ExitPair U)) (hJ : ∀ n,HasLawOn J (fun x=>(x.1 n,x.2)) (μ n))
    (hgraph : ∀ n,Recovers (μ n) (fun x=>reduceField p.r (restrictField (V (n+1)) x.2))
      (fun x=>x.1.exitPath (V n))) :
    Recovers J (fun x=>reduceField p.r x.2) (fun x n=>(x.1 n).exitPath (V n)) := by
  choose f hfm hfa using fun n=>(hgraph n).2
  obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hU
  have hr := seed_r_pos hp
  let F (g : ModField U p.r) (n : ℕ) : Curve := f n (g.part (V (n+1)))
  have hF : Measurable F := Measurable.of_eval fun n=>(hfm n).comp (measurable_mod_part hr (hV (n+1)) hU)
  refine ⟨((show Measurable (reduceField (U:=U) p.r) from fun _ h=>h).comp measurable_snd).aemeasurable,F,hF,?_⟩
  have ha (n : ℕ) : ∀ᵐ x∂J,f n (reduceField p.r (restrictField (V (n+1)) x.2))=(x.1 n).exitPath (V n) :=
    ae_of_ae_map (hJ n).1 ((hJ n).2.symm ▸ hfa n)
  filter_upwards [ae_all_iff.2 ha] with x hx
  funext n
  change f n ((reduceField p.r x.2).part (V (n+1)))=(x.1 n).exitPath (V n)
  rw [part_reduce hr (hV (n+1)) hφ]
  exact hx n

end IGBlueprint.Lib.N22_1
