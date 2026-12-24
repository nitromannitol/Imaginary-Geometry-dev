import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1ConUsual

/-!
# The half-plane sample behind an edge line (node 79.1, MeetOn old edge)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib
open QuantumZipper InteractingSLE

namespace IGBlueprint.Lib.N79_1
open IGBlueprint.AnnularCut

/-- The steps of the edge line `(c, ε)` of a cut. -/
abbrev eSteps (p : PairParameters) (J : AnnularCut) (c ε : ℝ) : Steps := J.edgeSteps p c ε

/-- The word of the edge line with root height `y`. -/
abbrev eWord (p : PairParameters) (J : AnnularCut) (s : Bool) (c ε y : ℝ) : Word :=
  (eSteps p J c ε).word p.q (-y) (pathAngle p s)

/-- A usual sample behind the edge line `(c, ε, y)` of the field `X`. -/
structure EdgeSample (p : PairParameters) (J : AnnularCut) (s : Bool) (c ε y : ℝ)
    (C : Set (Word × (Curve × HField))) (X : Fld J.window) (a : Stage) (g : HField) : Prop where
  usual : Usual p.q (eWord p J s c ε y) C a
    (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) g)
  field : restrictField (halfDisc c ε) g = J.edgeField p X c ε
  line : J.rawLine p s c ε y X = (a.path.map (translate ((-y : ℝ) : ℂ))).through
    (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

theorem ae_edgeSample (p : PairParameters) (J : AnnularCut) (hp : p.good) (hJ : J.marked) (s : Bool)
    (c ε : ℚ) (y : ℝ) (hok : J.refOk p s (.inr (c,ε,y))) (hl : (eWord p J s c ε y).legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired p.q u, (u,z) ∈ C) :
    ∀ᵐ X ∂J.gaussian p, ∃ a g, EdgeSample p J s c ε y C X a g := by
  obtain ⟨hε, h2, hy, -, hready⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hI := IGBlueprint.Root79Line2.edgeFacts_marked p J hJ
  have w := J.edgeWords p hp s
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hk : flowing p.q := hp.1
  have hb := edgeSteps_spec p J c hε'
  set F := Classical.epsilon (J.EdgeVersion p s c ε y) with hFd
  have hu := ae_usual_steps hk hb.1 (-y) (pathAngle p s) hready hl hC hfull
  have hae := edge_ae p J hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((J.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun X' => ∃ g, restrictField (halfDisc c ε) g = X' ∧ ∃ a : Stage,
      Usual p.q (eWord p J s c ε y) C a
        (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) g) ∧
      F X' = (a.path.map (translate ((-y : ℝ) : ℂ))).through
        (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℝ)‖ < ε})ᶜ) (by
      filter_upwards [hF.2, hu] with g h1 h2
      obtain ⟨a, ha, he⟩ := h2
      exact ⟨g, rfl, a, ha, by rw [h1, he]⟩)
  filter_upwards [hae] with X hX
  obtain ⟨g, hg, a, ha, he⟩ := hX
  exact ⟨a, g, ha, hg, he⟩


end IGBlueprint.Lib.N79_1
