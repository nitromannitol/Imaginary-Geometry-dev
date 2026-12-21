import IGBlueprint.Lib.N27_5PhysicalOpening
import IGBlueprint.Lib.N27_5RationalGap

/-! Instantiate the actual physical protected opening on each of the
selected ordinary rational cuts. The two readings use the same
original helper paths, successful cut records and common component. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedOpenings
open N27_5PhysicalOpening N27_5ActualFutureAccess N27_5LiveHistory N27_5SampleLiveLog
open N27_5SelectedGeometry N27_5SelectedFrontier N21_3

/-- A free opening of a selected actual rational cut, retaining the
full inward-coordinate continuation on its fresh physical interval. -/
structure ActualOpening (W : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) (q : ℚ) (v : ℝ) (S : Set ℂ) where
  opening : Protected (Ray.atClock (around W z) γ q) q z (Seed.flow k 0 0).ρ S
  gap : (Ray.atClock (around W z) γ q).X q∈Ioo 0 fullTurn
  d : ℝ→ℂ
  access : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 (cis ((Ray.atClock (around W z) γ q).w q)))
  path : ∀ u∈Ioc 0 (v-q),d u∈D \ {0} ∧
    chart ((Ray.atClock (around W z) γ q).inv q) (d u)+z=(Passage.ray W z γ k θ).pos (q+u)

/-- For an actual reached rational cut, choose the free protected
opening using its true force gap, actual driver and genuine future.
No comparison with an independently sampled trajectory is made. -/
theorem from_actual_cut {W : Window} {z : ℂ} {γ : Ray} {k θ : ℝ}
    (hk : flowing k) (hL : LiveLogGood (around W z) γ) (hH : LiveHistoryGood (around W z) γ)
    (hGeo : ∀ n,(γ n).geometricTo (Ray.endTime (around W z) γ n))
    (hGap : ∀ (n : ℕ) (s : ℚ),(s:ℝ)≤Ray.endTime (around W z) γ n→(γ n).X s∈Ioo 0 fullTurn)
    {q : ℚ} {v : ℝ} (hFresh : (Passage.ray W z γ k θ).freshInterval q v)
    {O L S : Set ℂ} {x₀ : ℂ} (hO : IsOpen O) (hClosed : IsClosed L)
    (hLaunch : (Passage.ray W z γ k θ).pos q∈O\\L)
    (hS : S=connectedComponentIn (O\\((Passage.ray W z γ k θ).earlier q∪L)) x₀)
    (hTail : (Passage.ray W z γ k θ).pos '' Ioc (q:ℝ) v⊆S) :
    Nonempty (ActualOpening W z γ k θ q v S) := by
  let A := Passage.ray W z γ k θ
  let e := Ray.atClock (around W z) γ q
  have hQ : Ray.live (around W z) γ q := hFresh.2.1 ⟨le_rfl,hFresh.1.le⟩
  let n := sInf {n | (q:ℝ)≤Ray.endTime (around W z) γ n}
  have hn : (q:ℝ)≤Ray.endTime (around W z) γ n := Nat.sInf_mem hQ
  have hG : e.geometricTo q := N30_1PastGeometry.geometricTo_absolute (hGeo n) hn
  have hE := (hG.2.2.2 q le_rfl).2.1
  have hGap' : e.X q∈Ioo 0 fullTurn := by
    change (γ n).X (min (q:ℝ) q)∈Ioo 0 fullTurn
    rw [min_self]
    exact hGap n q hn
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1,?_⟩
    simp only [Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hk.2]
  obtain ⟨d,hT,hPath,hTip⟩ := actual_future_access k θ hL hH hGeo hFresh
  have hD : ∀ᶠ u in 𝓝[>] (0:ℝ),d u∈D := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 hFresh.1)] with u hu
    exact (hPath u hu).1.1
  have hFuture : ∀ᶠ u in 𝓝[>] (0:ℝ),chart (e.inv q) (d u)+z∈S := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 hFresh.1)] with u hu
    rw [(hPath u hu).2]
    exact hTail (mem_image_of_mem _ ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have hOld : A.earlier q=(fun w : ℂ=>w+z) '' e.trace q :=
    earlier_eq_marked_trace hL hH (.flow k 0 0) θ 0 hQ
  have hPos : A.pos q=e.η q+z := pos_eq_atPoint hL (.flow k 0 0) θ 0 hQ
  obtain ⟨P⟩ := exists_protected hE (Ioo_subset_Icc_self hGap') hp.2 z hO hClosed hOld
    (hPos ▸ hLaunch) hS hD hT hFuture
  exact ⟨⟨P,hGap',d,hT,hPath⟩⟩

/-- Both selected actual ordinary helpers admit the protected free
openings simultaneously in the same original common component. -/
theorem exists_both {W : Window} {k : ℝ} (hk : flowing k)
    (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    (hGeo : ∀ i n,(γ i n).geometricTo (Ray.endTime (around W (z i)) (γ i) n))
    (hGap : ∀ (i n : ℕ) (s : ℚ),(s:ℝ)≤Ray.endTime (around W (z i)) (γ i) n→(γ i n).X s∈Ioo 0 fullTurn)
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L) :
    Nonempty (ActualOpening W (z g.i) (γ g.i) k (θ g.i) g.cutA.q g.cutA.stop g.domain) ∧
      Nonempty (ActualOpening W (z g.j) (γ g.j) k (θ g.j) g.cutB.q g.cutB.stop g.domain) := by
  obtain ⟨hA,hB⟩ := launch_frontiers g
  have hS := domain_eq_residual g
  refine ⟨from_actual_cut hk (hL g.i) (hH g.i) (hGeo g.i) (hGap g.i) g.cutA.fresh
    g.region.domain_open isClosed_closure hA.2 hS g.tailA,?_⟩
  exact from_actual_cut hk (hL g.j) (hH g.j) (hGeo g.j) (hGap g.j) g.cutB.fresh
    g.region.domain_open isClosed_closure hB.2 (by rw [union_comm];exact hS) g.tailB

end IGBlueprint.Lib.N27_5SelectedOpenings

#print axioms IGBlueprint.Lib.N27_5SelectedOpenings.from_actual_cut
#print axioms IGBlueprint.Lib.N27_5SelectedOpenings.exists_both
