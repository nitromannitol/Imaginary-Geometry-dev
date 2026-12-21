import IGBlueprint.Lib.N27_5GatePairAccess

/-! The two genuine selected rational launch records give both
ordered normalized gate charts, on the actual common component.
Their Borel common disk inverse reads the physically distinct
accesses of the two original compact histories. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedTransitions
open N27_5SelectedGeometry N27_5SelectedOpenings N27_5SelectedFrontier N27_5GatePairAccess
open N27_5OpeningBoundaryRead N27_5LiveHistory N27_5SampleLiveLog N27_5PhysicalOpening

/-- A genuine selected ray cut retains its full compact trace and
its actual reciprocal exterior chart. -/
theorem cut_data {W : Window} {z : ℂ} {γ : Ray} {q : ℝ}
    (hH : LiveHistoryGood (around W z) γ)
    (hGeo : ∀ n,(γ n).geometricTo (Ray.endTime (around W z) γ n))
    (hq : Ray.live (around W z) γ q) :
    let e := Ray.atClock (around W z) γ q
    e.atTip q ∧ IsCompact (e.trace q) := by
  intro e
  let n := sInf {n | q≤Ray.endTime (around W z) γ n}
  have hn : q≤Ray.endTime (around W z) γ n := Nat.sInf_mem hq
  have hG : e.geometricTo q := N30_1PastGeometry.geometricTo_absolute (hGeo n) hn
  obtain ⟨hc,h0,_⟩ := hH q hq
  have hClosed := N21_3.isClosed_trace e q h0 hc.continuousOn
  have hK := N21_3.isCompact_closure_trace (e:=e) ⟨hc,h0⟩ q
  rw [hClosed.closure_eq] at hK
  exact ⟨(hG.2.2.2 q le_rfl).2.1,hK⟩

/-- The actual selected residual component is open, so it is a
literal Window for the common conditional field read. -/
theorem domain_open {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b A k r R s t v V c ρ J L) : IsOpen g.domain := by
  rw [domain_eq_residual g]
  exact (g.region.domain_open.sdiff (isClosed_closure.union isClosed_closure)).connectedComponentIn

/-- For the chosen actual pair, either spatial ordering has an
eligible rational pole and the exact positive reflected local
transitions of both genuine earlier openings into the normalized
common chart. The input disk chart and inverse are the same Borel
selected readers throughout. -/
theorem both_orders {W : Window} {k : ℝ} (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    (hGeo : ∀ i n,(γ i n).geometricTo (Ray.endTime (around W (z i)) (γ i) n))
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L)
    (A₁ : ActualOpening W (z g.i) (γ g.i) k (θ g.i) g.cutA.q g.cutA.stop g.domain)
    (A₂ : ActualOpening W (z g.j) (γ g.j) k (θ g.j) g.cutB.q g.cutB.stop g.domain)
    {F G : ℂ→ℂ} (hF : IsConformalBijection F D g.domain) (hG : LeftInvOn G F D) :
    let f₁ := physical (Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q) g.cutA.q (z g.i) A₁.opening.o
    let f₂ := physical (Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q) g.cutB.q (z g.j) A₂.opening.o
    Nonempty (PairTransition F G f₁ f₂ (3*A₁.opening.o.R) (3*A₂.opening.o.R)) ∧
      Nonempty (PairTransition F G f₂ f₁ (3*A₂.opening.o.R) (3*A₁.opening.o.R)) := by
  intro f₁ f₂
  let S : Window := ⟨g.domain,domain_open g⟩
  let e₁ := Ray.atClock (around W (z g.i)) (γ g.i) g.cutA.q
  let e₂ := Ray.atClock (around W (z g.j)) (γ g.j) g.cutB.q
  have hq₁ := g.cutA.fresh.2.1 ⟨le_rfl,g.cutA.fresh.1.le⟩
  have hq₂ := g.cutB.fresh.2.1 ⟨le_rfl,g.cutB.fresh.1.le⟩
  obtain ⟨he₁,hK₁⟩ := cut_data (hH g.i) (hGeo g.i) hq₁
  obtain ⟨he₂,hK₂⟩ := cut_data (hH g.j) (hGeo g.j) hq₂
  have hFront := domain_eq_residual g
  have hPast₁ := earlier_eq_marked_trace (hL g.i) (hH g.i) (.flow k 0 0) (θ g.i) 0 hq₁
  have hPast₂ := earlier_eq_marked_trace (hL g.j) (hH g.j) (.flow k 0 0) (θ g.j) 0 hq₂
  have hOwn₁ : Disjoint ((fun w : ℂ=>w+z g.i) '' e₁.trace g.cutA.q) g.domain := by
    rw [←hPast₁]
    exact Set.disjoint_left.2 fun w hw hS=>
      (connectedComponentIn_subset _ _ (hFront ▸ hS)).2 (Or.inl hw)
  have hOwn₂ : Disjoint ((fun w : ℂ=>w+z g.j) '' e₂.trace g.cutB.q) g.domain := by
    rw [←hPast₂]
    exact Set.disjoint_left.2 fun w hw hS=>
      (connectedComponentIn_subset _ _ (hFront ▸ hS)).2 (Or.inr hw)
  obtain ⟨H,hHc,hHe⟩ := N27_5CommonAccess.exists_normalized_extension (S:=S) g.chart_extended hF
  obtain ⟨hu,hY⟩ := access_read_launch he₁.1 hK₁ A₁.opening hOwn₁ hF hG hHc hHe
  obtain ⟨hv,hZ⟩ := access_read_launch he₂.1 hK₂ A₂.opening hOwn₂ hF hG hHc hHe
  have hPos₁ := pos_eq_atPoint (hL g.i) (.flow k 0 0) (θ g.i) 0 hq₁
  have hPos₂ := pos_eq_atPoint (hL g.j) (.flow k 0 0) (θ g.j) 0 hq₂
  have hNe : accessRead (G∘f₁) 0≠accessRead (G∘f₂) 0 := by
    intro he
    change accessRead (G∘f₁) 0=accessRead (G∘f₂) 0 at he
    change H (accessRead (G∘f₁) 0)=pt (e₁.η g.cutA.q+z g.i) at hY
    change H (accessRead (G∘f₂) 0)=pt (e₂.η g.cutB.q+z g.j) at hZ
    rw [he,hZ] at hY
    exact launch_ne g (hPos₁.trans ((OnePoint.coe_injective hY).symm.trans hPos₂.symm))
  have hr₁ : 0<3*A₁.opening.o.R := by linarith [A₁.opening.valid.2.1]
  have hr₂ : 0<3*A₂.opening.o.R := by linarith [A₂.opening.valid.2.1]
  have hLim₁ := protected_real_limits he₁.1 hK₁ A₁.opening hOwn₁
  have hLim₂ := protected_real_limits he₂.1 hK₂ A₂.opening hOwn₂
  exact ⟨exists_pair_transition (S:=S) hF hG hr₁ hr₂ A₁.opening.diff A₂.opening.diff A₁.opening.inj A₂.opening.inj
    A₁.opening.maps A₂.opening.maps hLim₁ hLim₂ hu hv hNe,
    exists_pair_transition (S:=S) hF hG hr₂ hr₁ A₂.opening.diff A₁.opening.diff A₂.opening.inj A₁.opening.inj
    A₂.opening.maps A₁.opening.maps hLim₂ hLim₁ hv hu hNe.symm⟩

end IGBlueprint.Lib.N27_5SelectedTransitions

#print axioms IGBlueprint.Lib.N27_5SelectedTransitions.cut_data
#print axioms IGBlueprint.Lib.N27_5SelectedTransitions.domain_open
#print axioms IGBlueprint.Lib.N27_5SelectedTransitions.both_orders
