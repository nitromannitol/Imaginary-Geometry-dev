import IGBlueprint.Lib.N27_5DistinctEntries
import IGBlueprint.Lib.N27_5ReferenceLabels

/-! Deterministic gate geometry on the countable ordinary array. The
selected labels, rational cuts, polygon and chart basepoint are all
from the countable observation family fixed before sampling. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedGeometry
open N27_5DistinctEntries N27_5RecruitAtEntry N27_5RecruitedCut
open N27_5RecruitedChart N27_5LocalMatch N27_5RationalSquares
open N27_5LiveHistory N27_5SampleLiveLog

/-- All selected data for a common gate, including both actual
ordinary labels and the complete raw rational-cut histories. -/
structure Selected (a b : Passage) (A : ℕ→Passage) (k r R s t v V : ℝ)
    (c : ℂ) (ρ : ℝ) (J L : Set ℕ) where
  region : EntryRegion a b r R s t v V c ρ
  i : ℕ
  j : ℕ
  i_mem : i∈J
  j_mem : j∈L
  different : i≠j
  u : ℝ
  U : ℝ
  nearA : Set ℂ
  nearB : Set ℂ
  u_lt : u<s
  U_lt : U<t
  cutA : Cut a (A i) k region.entryA u region.endA region.domain nearA
  cutB : Cut b (A j) k region.entryB U region.endB region.domain nearB
  near_disjoint : Disjoint nearA nearB
  nearA_clear : Disjoint nearA (b.pos '' Ioc region.entryB region.endB)
  nearB_clear : Disjoint nearB (a.pos '' Ioc region.entryA region.endA)
  P : RawCurve
  Q : RawCurve
  rangeP : range P = pt '' (A i).earlier cutA.q
  rangeQ : range Q = pt '' (A j).earlier cutB.q
  base : ℚ×ℚ×ℚ
  domain : Set ℂ
  domain_eq : domain = connectedComponentIn
    (ball c ρ \\ (closedUnion region.polygon ∪ pt ⁻¹' range P ∪ pt ⁻¹' range Q)) (N14_1.ctr base)
  base_mem : N14_1.ctr base ∈ domain
  meeting_mem : a.pos s∈domain
  tailA : (A i).pos '' Ioc (cutA.q : ℝ) cutA.stop⊆domain
  tailB : (A j).pos '' Ioc (cutB.q : ℝ) cutB.stop⊆domain
  chart : SphereMap
  chart_extended : Extended chart disc (pt '' domain)
  matchA : localMatch a (A i) k s (cutA.clock s)
  matchB : localMatch b (A j) k t (cutB.clock t)

/-- The countable ordinary array supplies the compact raw history of
every actual live label and clock. -/
theorem ordinary_raw_history {W : Window} (z : ℕ→ℂ) (γ : ℕ→Ray) (k : ℝ) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i)) :
    ∀ i q, q∈(Passage.ray W (z i) (γ i) k (θ i)).I→
      ∃ P : RawCurve,range P=pt '' (Passage.ray W (z i) (γ i) k (θ i)).earlier q := by
  intro i q hq
  exact exists_raw_history (hL i) (hH i) (.flow k 0 0) (θ i) 0 hq

/-- On a single array carrier, the full positive geometric gate
selection is obtained from the original fresh equal-position
visits without any joint stopping request. -/
theorem exists_selected {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R s t v V : ℝ} {c : ℂ} {ρ : ℝ} {W : Set ℂ}
    (hρ : 0<ρ) (hrs : r<s) (hsv : s<v) (hRt : R<t) (htV : t<V)
    (ha : a.freshInterval r v) (hb : b.freshInterval R V)
    (har : a.pos r∉closure (ball c ρ)) (hbR : b.pos R∉closure (ball c ρ))
    (hs : a.pos s∈ball c ρ) (hMeet : a.pos s=b.pos t) (hNo : ¬a.sameIn b s t)
    (hW : IsOpen W) (hRoom : closure (ball c ρ)⊆W) (hJL : Disjoint J L)
    (hShortA : ∀ R E V, R<E→E<V→a.freshInterval R V→
      ∀ N∈𝓝 (a.pos R),∃ i∈J,a.confinedHelper (A i) k R E V N)
    (hShortB : ∀ R E V, R<E→E<V→b.freshInterval R V→
      ∀ N∈𝓝 (b.pos R),∃ i∈L,b.confinedHelper (A i) k R E V N)
    (hRaw : ∀ i q,q∈(A i).I→∃ P : RawCurve,range P=pt '' (A i).earlier q) :
    Nonempty (Selected a b A k r R s t v V c ρ J L) := by
  obtain ⟨region⟩ := exists_region hρ hrs hsv hRt htV ha hb har hbR hs hMeet hNo
  have hDomain : region.domain⊆ball c ρ := by
    rw [region.domain_eq]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have heW := hRoom (closure_mono hDomain region.frontA.1)
  have hfW := hRoom (closure_mono hDomain region.frontB.1)
  have ha' := fresh_mono ha le_rfl region.endA_lt.le (hrs.trans region.afterA)
  have hb' := fresh_mono hb le_rfl region.endB_lt.le (hRt.trans region.afterB)
  obtain ⟨i,j,u,U,N,M,hi,hj,hij,_,hus,_,hUt,hNM,hNB,hMA,⟨cA⟩,⟨cB⟩⟩ :=
    exists_pair_cuts region.beforeA region.entryA_lt region.afterA
      region.beforeB region.entryB_lt region.afterB ha' hb' region.domain_open hW
      region.frontA region.frontB region.distinct heW hfW region.tailA region.tailB hJL hShortA hShortB
  obtain ⟨P,hP⟩ := hRaw i cA.q (cA.fresh.2.1 ⟨le_rfl,cA.fresh.1.le⟩)
  obtain ⟨Q,hQ⟩ := hRaw j cB.q (cB.fresh.2.1 ⟨le_rfl,cB.fresh.1.le⟩)
  have hD : IsComp (ball c ρ \\ closedUnion region.polygon) region.domain := by
    have hx := region.domain_nonempty
    rw [region.domain_eq] at hx ⊢
    exact ⟨a.pos s,connectedComponentIn_subset _ _ hx,rfl⟩
  obtain ⟨base,hBase,hMeeting,hTailA,hTailB,F,hF⟩ := exists_rational_common_chart hρ hD
    region.base_connected cA cB region.frontA region.frontB hNM hNB hMA
    ⟨hus.le,region.afterA.le⟩ ⟨hUt.le,region.afterB.le⟩ hMeet P Q hP hQ
  let S := connectedComponentIn
    (ball c ρ \\ (closedUnion region.polygon ∪ pt ⁻¹' range P ∪ pt ⁻¹' range Q)) (N14_1.ctr base)
  exact ⟨⟨region,i,j,hi,hj,hij,u,U,N,M,hus,hUt,cA,cB,hNM,hNB,hMA,P,Q,hP,hQ,base,S,rfl,
    hBase,hMeeting,hTailA,hTailB,F,hF,cA.local_match s ⟨hus,region.afterA⟩,
    cB.local_match t ⟨hUt,region.afterB⟩⟩⟩

end IGBlueprint.Lib.N27_5SelectedGeometry

#print axioms IGBlueprint.Lib.N27_5SelectedGeometry.ordinary_raw_history
#print axioms IGBlueprint.Lib.N27_5SelectedGeometry.exists_selected
