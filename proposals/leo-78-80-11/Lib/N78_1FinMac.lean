import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.N78_1FinCutS
import IGBlueprint.Lib.N78_MacFinDet
import IGBlueprint.Lib.N78_SexDbl
import IGBlueprint.Lib.N77_1FinHeld

/-! Node 78.1: `mark_access`, from `N78_MacFin` over the common words, from the one visit of the mark at the level in question; the single tip is read
from `SingleTips`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_MacFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (startPt)
open IGBlueprint.Lib.N78_SexFin (CutOf PairOf OpenPointStep DoublePointStep)

/-- What is used of the pair, almost surely at a capacity where the tip is single and the second path visits the mark once. -/
theorem pair_ae (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (s : ℝ) (hs : ∀ᵐ x ∂P, singleTip x.1 s)
    (hone : ∀ᵐ x ∂P, ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t}) :
    ∀ᵐ x ∂P, (∃ a b : Passage, PairOf a b x s) ∧ ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t} := by
  filter_upwards [hP.2.1, hs, N77_1Fin.lifts_ordered p P hP, hone] with x h1 h2 h3 h4
  exact ⟨⟨_, _, h1.1, h1.2, (N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered h3).1 h3.1).1, h2, h3⟩, h4⟩

/-- **`mark_access`** (`MarkAccess-STATEMENT.lean`) in its words, with one more hypothesis: the second path visits the mark once. -/
theorem mark_access_of (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)
    (hone : ∀ᵐ x ∂P, ∀ I : AnnularCut, CutOf I x.1 (u - (n : ℝ)) → ∃ t : ℝ, x.2.times (startPt I true) = {t}) :
    ∀ᵐ x ∂P, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (n : ℝ))) ⊆ o.region → cutProp o x (u - (n : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (n : ℝ)) x := by
  have hs : ∀ᵐ x ∂P, singleTip x.1 (u - (n : ℝ)) := hu.mono fun x h => by
    have h1 := (h (-(n : ℚ))).1
    have e : u + ((-(n : ℚ) : ℚ) : ℝ) = u - (n : ℝ) := by push_cast; ring
    rwa [e] at h1
  filter_upwards [pair_ae p P hP _ hs hone] with x hx o I _ hI
  obtain ⟨⟨a, b, hab⟩, honce⟩ := hx
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hI
  have hC : CutOf I x.1 (u - (n : ℝ)) := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨t, ht⟩ := honce I hC
  have h6 := access_eq hC hab ht
  have h7 : I.fill = stubHull (orderedPrefix x.1 (u - (n : ℝ))) := by rw [← h1]; rfl
  rw [h7] at h6
  exact h6

/-- `mark_access` from `OpenPointStep`. -/
theorem mark_access_of_open (hZ : OpenPointStep) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (n : ℝ))) ⊆ o.region → cutProp o x (u - (n : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (n : ℝ)) x :=
  mark_access_of p P hp hP u hu n (N78_SexFin.onceAt_of_open hZ p P hp hP _)

end IGBlueprint.Lib.N78_MacFin
