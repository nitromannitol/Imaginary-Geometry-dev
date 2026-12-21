import IGBlueprint.Lib.RationalBallCover
import IGBlueprint.CompactExits
import IGBlueprint.Lib.N30_1PrefixParts

/-! Fixed countable centered exit and buffer windows. Every genuine
compact connected stopped history lying in an open observation
region is captured by some pair in this list, with strict room. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5ExitList
open N14_1 N30_1PrefixParts

abbrev BallIndex := Finset (ℚ×ℚ×ℚ)

def rationalWindow (S : BallIndex) : Window :=
  ⟨ballsU S,isOpen_iUnion fun b=>isOpen_iUnion fun _=>isOpen_ball⟩

/-- A finite union of closed rational balls is compact and contains
the closure of the corresponding open rational union. -/
theorem compact_rational_closure (S : BallIndex) :
    IsCompact (closure (points (rationalWindow S))) := by
  let K := ⋃ b∈S,closedBall (ctr b) (b.2.2:ℝ)
  have hK : IsCompact K := S.finite_toSet.isCompact_biUnion fun b hb=>isCompact_closedBall _ _
  have hSub : points (rationalWindow S)⊆K := by
    intro w hw
    obtain ⟨b,hb,hw⟩ := by simpa only [rationalWindow,points,ballsU,mem_iUnion] using hw
    exact mem_iUnion.2 ⟨b,mem_iUnion.2 ⟨hb,ball_subset_closedBall hw⟩⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hSub hK.isClosed)

/-- One finite rational union with its whole closure in the requested
open region and containing the given compact connected history. -/
theorem exists_rational_buffer {K : Set ℂ} (hK : IsCompact K) (hConn : IsConnected K)
    (h0 : 0∈K) {O : Window} (hKO : K⊆points O) :
    ∃ S : BallIndex,K⊆points (rationalWindow S) ∧ exitWindow (rationalWindow S) O := by
  obtain ⟨S,hS,hPre,hClosed⟩ := exists_ballsU_cover hK hConn.2 hConn.1 O.isOpen hKO
  have hSub : closure (points (rationalWindow S))⊆⋃ b∈S,closedBall (ctr b) (b.2.2:ℝ) := by
    apply closure_minimal
    · exact iUnion_mono fun b=>iUnion_mono fun _=>ball_subset_closedBall
    · exact S.finite_toSet.isClosed_biUnion fun b hb=>isClosed_closedBall
  refine ⟨S,hS, hS h0,⟨⟨0,hS h0⟩,hPre⟩,compact_rational_closure S,hSub.trans ?_⟩
  exact iUnion_subset fun b=>iUnion_subset fun hb=>hClosed b hb

/-- The centered nested pair is eligible independently of its
containing proper background or its particular field. -/
def PairIndex := {p : BallIndex×BallIndex //
  exitWindow (rationalWindow p.1) (rationalWindow p.2) ∧
    IsConnected (points (rationalWindow p.2))}

instance : Countable PairIndex := inferInstanceAs (Countable {p : BallIndex×BallIndex // _})

def inner (i : PairIndex) : Window := rationalWindow i.1.1

def outer (i : PairIndex) : Window := rationalWindow i.1.2

/-- Every compact connected actual centered history fits one of the
fixed listed pairs in the given observation region. -/
theorem exists_exit_pair {K : Set ℂ} (hK : IsCompact K) (hConn : IsConnected K)
    (h0 : 0∈K) {O : Window} (hKO : K⊆points O) :
    ∃ i : PairIndex,K⊆points (inner i) ∧ insideCompactly (outer i) O := by
  obtain ⟨S,hS,hSV⟩ := exists_rational_buffer hK hConn h0 hKO
  obtain ⟨T,hT,hTO⟩ := exists_rational_buffer hSV.2.2.1 hSV.2.1.closure
    (subset_closure (hS h0)) hSV.2.2.2
  let i : PairIndex := ⟨(S,T),⟨hSV.1,hSV.2.1,hSV.2.2.1,hT⟩,hTO.2.1⟩
  exact ⟨i,hS,hTO.2.2⟩

instance : Nonempty PairIndex := by
  obtain ⟨i,_,_⟩ := exists_exit_pair isCompact_singleton (isConnected_singleton : IsConnected ({0}:Set ℂ))
    (mem_singleton 0) (O:=⊤) (subset_univ _)
  exact ⟨i⟩

/-- The entire compact physical history, including its starting seed,
is connected as the image of the compact prefix parameter. -/
theorem isConnected_history {η : ℝ→ℂ} {z : ℂ} {T : ℝ}
    (hc : ContinuousOn η (Iic T)) (h0 : Tendsto η atBot (𝓝 z)) :
    IsConnected (insert z (η '' Iic T)) := by
  let f (u : unitInterval) := prefixParam η z T u
  have hf : Continuous f := (continuousOn_prefixParam hc h0).domRestrict
  have he : range f=insert z (η '' Iic T) := by
    have h := range_prefixRaw hc h0
    change range (pt∘f)=pt '' insert z (η '' Iic T) at h
    rw [Set.range_comp] at h
    exact Set.image_injective.mpr OnePoint.coe_injective h
  rw [←he]
  exact isConnected_range hf

end IGBlueprint.Lib.N27_5ExitList

#print axioms IGBlueprint.Lib.N27_5ExitList.compact_rational_closure
#print axioms IGBlueprint.Lib.N27_5ExitList.exists_rational_buffer
#print axioms IGBlueprint.Lib.N27_5ExitList.exists_exit_pair
#print axioms IGBlueprint.Lib.N27_5ExitList.isConnected_history
