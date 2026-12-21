import IGBlueprint.Lib.N27_5ActualCorridorLaw
import IGBlueprint.Lib.N27_5SelectedSurveyMean

/-! The actual selected two-cut survey yields the one common
corridor observation of the original conditional field, with the
same reference word determined by its calibrated derivative lifts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5SelectedCorridor
open N27_5SelectedGeometry N27_5SelectedOpenings N27_5SelectedTransitions
open N27_5LiveHistory N27_5SampleLiveLog N27_5PhysicalOpening N27_5PhysicalPhase
open N27_5GatePairAccess N27_5GateNormalization N27_5GateData N27_5GateChartRead
open N27_5SelectedMean N27_5CommonBoundaryEscape N27_5ActualCorridorLaw N27_5CorridorShape

/-- The actual original old histories supply genuine B-boundary
escape in both normalized launch intervals. These are the same
transition maps and the same integers as the matched mean. -/
theorem from_selected {W B : Window} {k : ℝ} (hk : flowing k)
    (hW : ZBAdmissible W) (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    (hGeo : ∀ i n,(γ i n).geometricTo (Ray.endTime (around W (z i)) (γ i) n))
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L)
    (A₁ : ActualOpening W (z g.i) (γ g.i) k (θ g.i) g.cutA.q g.cutA.stop g.domain)
    (A₂ : ActualOpening W (z g.j) (γ g.j) k (θ g.j) g.cutB.q g.cutB.stop g.domain)
    {F G : ℂ→ℂ}
    (T : PairTransition F G
      (physical (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q (z g.i) A₁.opening.o)
      (physical (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q (z g.j) A₂.opening.o)
      (3*A₁.opening.o.R) (3*A₂.opening.o.R))
    (hSB : g.domain⊆points B)
    (hB : points B=points W\\((Passage.ray W (z g.i) (γ g.i) k (θ g.i)).earlier g.cutA.q ∪
      (Passage.ray W (z g.j) (γ g.j) k (θ g.j)).earlier g.cutB.q))
    {m : ℂ→ℝ} (hm : Harmonic (points B) m)
    (d : Matched ⟨g.domain,domain_open g⟩ (F∘diskChart T.pole T.u T.v) m k (θ g.i) (θ g.j) T.T₁ T.T₂
      (ownPhase (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q A₁.opening.o)
      (ownPhase (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q A₂.opening.o)) :
    ∃ ε : ℝ,0<ε ∧ ε<1/2 ∧
      ∀ (r a : ℚ) (N : ℕ),0<(r:ℝ)→(r:ℝ)<ε→0<(a:ℝ)→(a:ℝ)<(r:ℝ)/2→2≤(N:ℝ)→
        let U := F∘diskChart T.pole T.u T.v
        let C := corridor r a N U (fun z=>turnRead U z z)
        let J := gateSteps k (θ g.i-(d.leftTurn:ℝ)*fullTurn) (θ g.j-(d.rightTurn:ℝ)*fullTurn)
        C.fits B ∧ Equivalent ((gffLaw B m).map (coordField C.obs C.f C.a (chi k)))
          (J.law.map (restrictField C.obs)) := by
  let e₁ := Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q
  let e₂ := Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q
  have hBW : B≤W := by change points B⊆points W;rw [hB];exact diff_subset
  have hBG : Greenian B := ⟨⟨a.pos s,hSB g.meeting_mem⟩,zbAdmissible_mono hBW hW⟩
  have hq₁ := g.cutA.fresh.2.1 ⟨le_rfl,g.cutA.fresh.1.le⟩
  have hq₂ := g.cutB.fresh.2.1 ⟨le_rfl,g.cutB.fresh.1.le⟩
  obtain ⟨hE₁,hK₁⟩ := cut_data (hH g.i) (hGeo g.i) hq₁
  obtain ⟨hE₂,hK₂⟩ := cut_data (hH g.j) (hGeo g.j) hq₂
  have hOld₁ := earlier_eq_marked_trace (hL g.i) (hH g.i) (.flow k 0 0) (θ g.i) 0 hq₁
  have hOld₂ := earlier_eq_marked_trace (hL g.j) (hH g.j) (.flow k 0 0) (θ g.j) 0 hq₂
  have hCl₁ : Disjoint ((fun w : ℂ=>w+z g.i) '' e₁.trace g.cutA.q) (points B) := by
    rw [←hOld₁,hB]
    exact Set.disjoint_left.2 fun w hw h=>h.2 (Or.inl hw)
  have hCl₂ : Disjoint ((fun w : ℂ=>w+z g.j) '' e₂.trace g.cutB.q) (points B) := by
    rw [←hOld₂,hB]
    exact Set.disjoint_left.2 fun w hw h=>h.2 (Or.inr hw)
  obtain ⟨e₀,he₀,hEscape₀⟩ := actual_escape hE₁.1 hK₁ A₁.opening hCl₁ T.small₁.1 T.small₁.2
    T.analytic₁ T.real₁ T.map₁ T.inj₁ (x:=0) (by simpa using T.base₁) T.chart₁
  obtain ⟨e₁',he₁',hEscape₁⟩ := actual_escape hE₂.1 hK₂ A₂.opening hCl₂ T.small₂.1 T.small₂.2
    T.analytic₂ T.real₂ T.map₂ T.inj₂ (x:=1) (by simpa using T.base₂) T.chart₂
  exact equivalent_of_matched hk.1 d hSB hBG hm he₀ he₁' (by simpa using hEscape₀) hEscape₁

end IGBlueprint.Lib.N27_5SelectedCorridor

#print axioms IGBlueprint.Lib.N27_5SelectedCorridor.from_selected
