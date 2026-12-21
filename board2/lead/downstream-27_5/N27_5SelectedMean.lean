import IGBlueprint.Lib.N27_5ActualLaunchRead
import IGBlueprint.Lib.N27_5SelectedSurvey
import IGBlueprint.Lib.N27_5GateChartRead

/-! The two actual selected ordinary histories and their common
conditional harmonic representative determine the gate word of the
same literal normalized chart, with its Borel divided-difference lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedMean
open N27_5ActualLaunchRead N27_5SelectedGeometry N27_5SelectedOpenings
open N27_5SelectedFrontier N27_5SelectedTransitions N27_5PhysicalOpening
open N27_5LiveHistory N27_5SampleLiveLog N27_5RecordedBankRead
open N27_5PairedMeanMatch N27_5GatePairAccess N27_5GateChartRead
open N27_5GateNormalization N27_5GateData N27_5PhysicalPhase

/-- A common field survivor which excludes the actual complete old
history is inside the individual physical survivor. -/
theorem le_individual {W B : Window} {z : ℂ} {γ : Ray} {k θ q : ℝ}
    (hLog : LiveLogGood (around W z) γ) (hHist : LiveHistoryGood (around W z) γ)
    (hq : Ray.live (around W z) γ q) (hBW : B≤W)
    (hClear : Disjoint (points B) ((Passage.ray W z γ k θ).earlier q)) :
    B≤N27_5OwnOpeningRead.survivor W (Ray.atClock (around W z) γ q) q z := by
  have hOld := earlier_eq_marked_trace hLog hHist (.flow k 0 0) θ 0 hq
  change points B⊆interior (points W\\(fun w : ℂ=>w+z) '' (Ray.atClock (around W z) γ q).trace q)
  rw [←hOld,(W.isOpen.sdiff isClosed_closure).interior_eq]
  exact fun w hw=>⟨hBW hw,fun h=>Set.disjoint_left.1 hClear hw h⟩

/-- All calibrated mean data retain the literal normalized chart,
the canonical Borel phase and the common pair of reference heights. -/
structure Matched (S : Window) (F : ℂ→ℂ) (m : ℂ→ℝ) (k θ φ : ℝ)
    (T₁ T₂ : ℂ→ℂ) (b₁ b₂ : ℂ→ℝ) where
  conformal : IsConformalBijection F H (points S)
  leftTurn : ℤ
  rightTurn : ℤ
  δ₀ : ℝ
  δ₁ : ℝ
  turnPositive₀ : 0<δ₀
  turnPositive₁ : 0<δ₁
  turn₀ : ∀ z∈halfDisk δ₀,b₁ z-turnRead F (T₁ z) (T₁ z)=(deriv T₁ z).arg+(leftTurn:ℝ)*fullTurn
  turn₁ : ∀ z∈halfDisk δ₁,b₂ z-turnRead F (T₂ z) (T₂ z)=(deriv T₂ z).arg+(rightTurn:ℝ)*fullTurn
  r₀ : ℝ
  r₁ : ℝ
  positive₀ : 0<r₀
  positive₁ : 0<r₁
  leftMean : ∀ t∈Ioo (-r₀) r₀,Tendsto
    (fun z=>m (F z)-chi k*turnRead F z z-
      (gateSteps k (θ-(leftTurn:ℝ)*fullTurn) (φ-(rightTurn:ℝ)*fullTurn)).mean z)
    (𝓝[H] (t:ℂ)) (𝓝 0)
  rightMean : ∀ t∈Ioo (-r₁) r₁,Tendsto
    (fun z=>m (F (z+1))-chi k*turnRead F (z+1) (z+1)-
      (gateSteps k (θ-(leftTurn:ℝ)*fullTurn) (φ-(rightTurn:ℝ)*fullTurn)).mean (z+1))
    (𝓝[H] (t:ℂ)) (𝓝 0)

/-- The original physical conditional mean on the common survivor
matches the common reference word for these two actual cuts. -/
theorem from_records {W B : Window} (hW : W≠⊤) {k : ℝ} (hk : flowing k)
    (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    (hGeo : ∀ i n,(γ i n).geometricTo (Ray.endTime (around W (z i)) (γ i) n))
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L)
    (A₁ : ActualOpening W (z g.i) (γ g.i) k (θ g.i) g.cutA.q g.cutA.stop g.domain)
    (A₂ : ActualOpening W (z g.j) (γ g.j) k (θ g.j) g.cutB.q g.cutB.stop g.domain)
    {m₁ m₂ mUnion : ℂ→ℝ} {M : Fld W}
    {M₁ : Fld (around W (z g.i))} {M₂ : Fld (around W (z g.j))}
    (hP₁ : properData (around W (z g.i)) m₁) (hP₂ : properData (around W (z g.j)) m₂)
    (R₁ : Recorded W (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q (z g.i) k (θ g.i) m₁ M₁ M B)
    (R₂ : Recorded W (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q (z g.j) k (θ g.j) m₂ M₂ M B)
    (hRoom : ball c ρ⊆points W) (hSB : g.domain⊆points B)
    (hB : points B=points W\\((Passage.ray W (z g.i) (γ g.i) k (θ g.i)).earlier g.cutA.q ∪
      (Passage.ray W (z g.j) (γ g.j) k (θ g.j)).earlier g.cutB.q))
    (hm : Harmonic (points B) mUnion) (hRep : Represents M (points B) mUnion)
    {F G : ℂ→ℂ} (hF : IsConformalBijection F D g.domain)
    (T : PairTransition F G
      (physical (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q (z g.i) A₁.opening.o)
      (physical (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q (z g.j) A₂.opening.o)
      (3*A₁.opening.o.R) (3*A₂.opening.o.R)) :
    Nonempty (Matched ⟨g.domain,domain_open g⟩ (F∘diskChart T.pole T.u T.v) mUnion k (θ g.i) (θ g.j) T.T₁ T.T₂
      (ownPhase (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q A₁.opening.o)
      (ownPhase (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q A₂.opening.o)) := by
  let U := F∘diskChart T.pole T.u T.v
  have hBW : B≤W := by change points B⊆points W;rw [hB];exact diff_subset
  have hO : g.region.domain⊆points W := by
    rw [g.region.domain_eq]
    exact (connectedComponentIn_subset _ _).trans (diff_subset.trans hRoom)
  have hq₁ := g.cutA.fresh.2.1 ⟨le_rfl,g.cutA.fresh.1.le⟩
  have hq₂ := g.cutB.fresh.2.1 ⟨le_rfl,g.cutB.fresh.1.le⟩
  have hCl₁ : Disjoint (points B) ((Passage.ray W (z g.i) (γ g.i) k (θ g.i)).earlier g.cutA.q) := by
    rw [hB];exact Set.disjoint_left.2 fun w hw h=>hw.2 (Or.inl h)
  have hCl₂ : Disjoint (points B) ((Passage.ray W (z g.j) (γ g.j) k (θ g.j)).earlier g.cutB.q) := by
    rw [hB];exact Set.disjoint_left.2 fun w hw h=>hw.2 (Or.inr h)
  have hBA := le_individual (hL g.i) (hH g.i) hq₁ hBW hCl₁
  have hBB := le_individual (hL g.j) (hH g.j) hq₂ hBW hCl₂
  obtain ⟨hA,hB'⟩ := launch_frontiers g
  have hS := domain_eq_residual g
  obtain ⟨left,hf₁,hT₁,hb₁⟩ := from_record hW hk (hL g.i) (hH g.i) (hGeo g.i) g.cutA.fresh A₁
    g.region.domain_open hO isClosed_closure hA.2 hS g.tailA hSB hBW hP₁ R₁ hBA hm hRep
    T.small₁.1 T.analytic₁ T.real₁ T.map₁ T.inj₁ (x:=0) (by simpa using T.base₁) T.chart₁
  obtain ⟨right,hf₂,hT₂,hb₂⟩ := from_record hW hk (hL g.j) (hH g.j) (hGeo g.j) g.cutB.fresh A₂
    g.region.domain_open hO isClosed_closure hB'.2 (by rw [union_comm];exact hS) g.tailB hSB hBW hP₂ R₂ hBB hm hRep
    T.small₂.1 T.analytic₂ T.real₂ T.map₂ T.inj₂ (x:=1) (by simpa using T.base₂) T.chart₂
  have hU : IsConformalBijection U H g.domain := normalized_chart hF T.order
  have hPhase := (turnRead_full_spec hU.1 hU.2.injOn).1
  let S : Window := ⟨g.domain,domain_open g⟩
  have hmS : Harmonic (points S) mUnion := hm.mono hSB
  obtain ⟨i,j,δ₀,δ₁,R₀,R₁,hδ₀,hδ₀r,hδ₁,hδ₁r,hTurn₀,hTurn₁,hR₀,hR₁,hM₀,hM₁⟩ :=
    paired_match_full (S:=S) hU.1 hU.2.mapsTo hmS hPhase left right
  exact ⟨⟨hU,i,j,δ₀,δ₁,hδ₀,hδ₁,by simpa only [hT₁,hb₁] using hTurn₀,
    by simpa only [hT₂,hb₂] using hTurn₁,R₀,R₁,hR₀,hR₁,hM₀,hM₁⟩⟩

end IGBlueprint.Lib.N27_5SelectedMean

#print axioms IGBlueprint.Lib.N27_5SelectedMean.le_individual
#print axioms IGBlueprint.Lib.N27_5SelectedMean.from_records
