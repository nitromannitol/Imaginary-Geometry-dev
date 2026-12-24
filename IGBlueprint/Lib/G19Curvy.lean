import IGBlueprint.S30Observation
import IGBlueprint.S30Access
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N25_1FinRec
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N30_1ArcFrontier
import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.Lib.N38_6FinFresh
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.Lib.N46_3FinEnd

/-!
Almost surely every complete line of a plane run is the sequence of one plane ray, shifted by an integer, which is
generated, has a continuous curve from the start to infinity and is fresh at every rational time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.G19

open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- What is used of the plane ray of a line. -/
structure Curvy (a : PlaneRay) : Prop where
  gen : a.generated
  tip : Lib.N29_1.TipProps a
  fresh : ∀ q : ℚ, a.freshTip q

theorem ae_curvy (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (i : Fin n) :
    ∀ᵐ x ∂P, ∃ a : PlaneRay, Curvy a ∧ ∃ k : ℤ, r.γ x i = (a.addIndex k).sequence := by
  have hq : d.p.good := hr.1.1
  obtain ⟨-, -, hs⟩ := hr.1.2.2.2.2.2.2.1 i
  obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hray : ∀ᵐ v ∂d.p.rayLaw, ∀ q : ℚ, v.freshTip q :=
    ae_all_iff.2 fun q : ℚ => Lib.N38_6Fin.freshStep d.p.q d.p.ρ d.p.μ hq.1 hq.2 q
  have hent : ∀ᵐ y ∂entrance d.p, Curvy y.1 := by
    have h2 := hray
    rw [← Lib.N24_5.Closed.map_fst_entrance hq] at h2
    filter_upwards [Lib.N46_3Fin.ent_facts hq, ae_of_ae_map measurable_fst.aemeasurable h2]
      with y h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  rw [← he.2] at hent
  filter_upwards [hal, ae_of_ae_map he.1 hent] with x h3 hx
  obtain ⟨k, -, hk⟩ := h3
  exact ⟨e x, hx, k, hk⟩

end IGBlueprint.Lib.G19
