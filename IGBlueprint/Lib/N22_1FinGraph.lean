import IGBlueprint.Lib.N22_1FinCore

/-!
# Node 22.1: the graph clause from a statement about the plane coupling alone

`PlaneLocal p V O`: if the whole-plane trace is a function of the whole field modulo `r`, then the
trace stopped on leaving `V` is a function of the field modulo `r` on `O`. The comparison of the
pair of local field and stopped trace carries this to every proper domain (`graphExit_of_plane`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

variable {U V O : Window} {p : Seed} {m : ℂ → ℝ}

/-- Locality of the graph of the plane coupling. -/
def PlaneLocal (p : Seed) (V O : Window) : Prop :=
  PlaneGraph p → Recovers (entrance p) (fun x => x.2.part O) (fun x => x.1.exitPath V)

theorem graphExit_of_plane (hp : p.good) (hent : (entrance p).map Prod.fst = p.rayLaw)
    (hV : exitWindow V U) (hO : exitWindow O U)
    (hE : ExistsExit p U m V O) (hQ : UniqueExit p U m V) (hL : PlaneLocal p V O) :
    GraphExit p U m V O := by
  intro hg
  obtain ⟨hA, f, hf, hfe⟩ := hL hg
  have hac := exit_transfer_of_core hp hent hV hO hE hQ
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  obtain ⟨J, hJ, -⟩ := hE
  have hJe := eq_exitJoint hQ hJ
  have hmeas : MeasurableSet {z : ModField O p.r × Curve | f z.1 = z.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  have hx : AEMeasurable (fun x : PlanePair p => x.1.exitPath V) (entrance p) :=
    ⟨fun x => exitCurve V x.1, (measurable_exitCurve V).comp measurable_fst,
      (ae_entrance_starts hp hent).mono fun x hx => (exitCurve_eq V hx.1).symm⟩
  have h1 : ∀ᵐ z ∂(entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)),
      f z.1 = z.2 := (ae_map_iff (hA.prodMk hx) hmeas).2 hfe
  have hJr : AEMeasurable (fun x : ExitPair U =>
      (reduceField p.r (restrictField O x.2), x.1.exitPath V)) (exitJoint p m V U) := by
    rw [← hJe]
    exact (((measurable_reduceField _).comp ((N2_3R.measurable_restrictField hOU).comp
      measurable_snd)).aemeasurable).prodMk ⟨fun x => exitCurve V x.1,
        (measurable_exitCurve V).comp measurable_fst, (ae_adm hJ).mono fun x hx =>
          (exitCurve_eq V (starts_of hx.good hx.tendsto)).symm⟩
  exact ⟨((measurable_reduceField _).comp ((N2_3R.measurable_restrictField hOU).comp
      measurable_snd)).aemeasurable, f, hf, ae_of_ae_map hJr (hac.ae_le h1)⟩

end IGBlueprint.Lib.N22_1Fin
