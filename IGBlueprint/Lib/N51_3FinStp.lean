import IGBlueprint.Lib.N51_3FinDefs
import IGBlueprint.Lib.N51_3FinTou
import IGBlueprint.Lib.N44_1FinSub
import IGBlueprint.Lib.N43_1FinHalf

/-!
# Node 51.3: the steps and their assembly

Notation: `J = w.field K`, `B g` the boundary tree, `D i` the fusion of the branch to `z i`, `t i` its position in the tour.

* `BranchStep`: the boundary branches have the properties `BTree` (start, one visit of the target, growth, agreement up to the separation, no
  visit between the target and the closing). `SuffixStep`: their suffixes are small. The tour itself is `BTree.tour` (proved).
* `PlaceStep`: the position of a cell. `DenseStep`: the cells are dense in the tour.
* `InsertStep`: the blocks are inserted into the tour.
* `ListStep`: the result does not depend on the lists. `UniqueStep`: it is unique.
* `MeasStep`: it is a measurable function of the field.
* `ShapeStep`, `ProjStep`, `RecStep`: the clauses of `FillingGraph`. `PhysStep`: the clauses in a bounded domain.
* `ChordStep`: for a filling word the blocks are inserted into the chord. `ChordOne`: this determines the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **51.2**; the same text as `N51_2Fin.Statement`. -/
def Open51_2 : Prop := ∀ (K : ℝ) (w : Word) (e : BoundaryList) (U : Window) (a b : Sph)
    (f : SphereMap) (_hK : narrow K) (_hw : w.twoEnded K) (_he : e.good)
    (_hb : Bornology.IsBounded (points U)) (_hf : StripChart f (onSphere U) a b),
    ∀ᵐ g ∂w.field K, (boundaryTree K w e g).smallSuffixes (onSphere U) f

/-- The inputs. -/
def Inputs : Prop := Open35_3 ∧ Stm49_2 ∧ N51_1Fin.Statement ∧ Open51_2

/-! ### The tour -/

/-- **The boundary branches.** -/
def BranchStep : Prop := Inputs → ∀ K w e, narrow K → w.twoEnded K → BoundaryList.good e →
  ∀ᵐ g ∂w.field K, BTree (range e) fun v => targetBranch K w v g

/-- **Small suffixes**, in the metric of the sphere. -/
def SuffixStep : Prop := Inputs → ∀ K w e, narrow K → w.twoEnded K → BoundaryList.good e →
  ∀ᵐ g ∂w.field K, Sfx (range e) fun v => targetBranch K w v g

/-- **The position of a cell**: the tour is there at the end of the cut, and two cells have the same position only if they are equal. -/
def PlaceStep : Prop := Inputs → ∀ K w e z, narrow K → w.twoEnded K → BoundaryList.good e → inHalf z →
  ∀ᵐ g ∂w.field K, ∀ Z v, (boundaryTree K w e g).tours e Z v →
    let D := fusedAt K w g ∘ z
    let t := position (boundaryTree K w e g) v ∘ D
    (∀ i, t i ∈ unitInterval ∧ Z.run (t i) = (Fusion.past (D i)).finish) ∧ ∀ i j, t i = t j ↔ Fusion.cell (D i) = Fusion.cell (D j)

/-- **The cells are dense in the tour.** -/
def DenseStep : Prop := Inputs → ∀ K w e z, narrow K → w.twoEnded K → BoundaryList.good e → inHalf z →
  ∀ᵐ g ∂w.field K, ∀ Z v, (boundaryTree K w e g).tours e Z v →
    closure (range (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z)) = unitInterval

/-! ### The insertion -/

/-- **The insertion of the blocks.** Each seed is visited once, at a dense set of times. -/
def InsertStep : Prop := Inputs → ∀ K w e z, narrow K → w.twoEnded K → BoundaryList.good e → inHalf z →
  ∀ᵐ g ∂w.field K, ∀ Z v, (boundaryTree K w e g).tours e Z v →
    let D := fusedAt K w g ∘ z
    let t := position (boundaryTree K w e g) v ∘ D
    (∀ i, t i ∈ unitInterval ∧ Z.run (t i) = (Fusion.past (D i)).finish) → (∀ i j, t i = t j ↔ Fusion.cell (D i) = Fusion.cell (D j)) →
    closure (range t) = unitInterval → ∃ X, tourInsertions K w g e z X ∧ X.denseVisits z

/-- **The result does not depend on the lists.** -/
def ListStep : Prop := Inputs → ∀ K w e z e' z', narrow K → w.twoEnded K → BoundaryList.good e → inHalf z → BoundaryList.good e' → inHalf z' →
  ∀ᵐ g ∂w.field K, ∀ X, tourInsertions K w g e z X → tourInsertions K w g e' z' X

/-- **The result is unique** (deterministic). -/
def UniqueStep : Prop := ∀ K w g e z X X', BoundaryList.good e → inHalf z → tourInsertions K w g e z X → tourInsertions K w g e z X' →
  X.denseVisits z → X'.denseVisits z → X = X'

/-- **The result is measurable.** -/
def MeasStep : Prop := Inputs → ∀ K w e z, narrow K → w.twoEnded K → BoundaryList.good e → inHalf z →
  (∀ᵐ g ∂w.field K, ∃ X, tourInsertions K w g e z X ∧ X.denseVisits z) →
    ∃ G : HGraph, Measurable G ∧ ∀ᵐ g ∂w.field K, tourInsertions K w g e z (G g) ∧ (G g).denseVisits z

/-! ### The clauses of the filling -/

/-- `G` is the insertion for all lists. -/
def Tours (K : ℝ) (w : Word) (G : HGraph) : Prop := Measurable G ∧ ∀ e, BoundaryList.good e → ∀ z, inHalf z →
  ∀ᵐ g ∂w.field K, tourInsertions K w g e z (G g) ∧ (G g).denseVisits z

/-- **The shape.** -/
def ShapeStep : Prop := Inputs → ∀ K w G, narrow K → w.twoEnded K → Tours K w G → ∀ᵐ h ∂w.field K,
  (G h).start = pt 0 ∧ (G h).finish = pole ∧ (G h).times pole = {1} ∧ (G h).trace = closure half ∧ (G h).blocks half ∧
    (G h).fillsBefore half pole

/-- **The projections.** -/
def ProjStep : Prop := Inputs → ∀ K w G, narrow K → w.twoEnded K → Tours K w G → ∀ v ∈ closure half, ∀ᵐ h ∂w.field K,
  (G h).projectsTo half v (targetBranch K w v h)

/-- **The curve determines the field.** -/
def RecStep : Prop := Inputs → ∀ K w G, narrow K → w.twoEnded K → Tours K w G → Recovers (w.field K) G id

/-- **The clauses in a bounded domain.** -/
def PhysStep : Prop := Inputs → ∀ K w G, narrow K → w.twoEnded K → FillingGraph K w G → ∀ (U : Window) (a b : Sph) (f : SphereMap),
  Bornology.IsBounded (points U) → StripChart f (onSphere U) a b → physicalFilling K w G f U

/-- **Filling words**: the blocks are inserted into the chord. -/
def ChordStep : Prop := Inputs → ∀ K w G, narrow K → w.twoEnded K → w.filling K → Tours K w G → jordanFilling K w G → ∀ z, inHalf z →
  ∀ᵐ g ∂w.field K, chordInsertions K w g z (G g)

/-- **The insertion into the chord is unique** (deterministic). -/
def ChordOne : Prop := ∀ K w g z X X', inHalf z → chordInsertions K w g z X → chordInsertions K w g z X' →
  X.denseVisits z → X'.denseVisits z → X = X'

/-! ### The assembly -/

theorem exists_good : ∃ e : BoundaryList, e.good := by
  haveI := CurveBorel.sph_secondCountable
  have hp : pole ∈ frontier half := bd_zero ▸ bd_mem 0
  haveI : Nonempty (frontier half) := ⟨⟨pole, hp⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (frontier half)
  refine ⟨fun n => Nat.casesOn n pole fun m => (d m : Sph), ?_, ⟨0, rfl⟩, fun x hx => ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hp
    | succ m => exact (d m).2
  · have h1 := map_mem_closure (f := ((↑) : frontier half → Sph)) continuous_subtype_val (hd ⟨x, hx⟩) (t := range fun m => (d m : Sph))
      (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩)
    refine closure_mono ?_ h1
    rintro _ ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩

/-- A countable dense set of points is the range of a list without repetitions. -/
theorem list_of {A : Set ℂ} (hc : A.Countable) (hA : A ⊆ H) (hd : H ⊆ closure A) : ∃ z : SeedList, inHalf z ∧ range z = A := by
  have hinf : A.Infinite := by
    intro hf
    rw [hf.isClosed.closure_eq] at hd
    refine (hf.subset hd) |>.not_infinite ?_
    refine infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) + Complex.I) (fun a b h => ?_) fun n => ?_
    · simpa using h
    · show 0 < ((n : ℂ) + Complex.I).im
      simp
  haveI := hc.to_subtype
  haveI := hinf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    ext x; exact ⟨by rintro ⟨n, rfl⟩; exact (e n).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨fun n => e n, ⟨⟨by rw [hr]; exact hA, by rw [hr]; exact hd⟩, fun a b h => e.injective (Subtype.ext h)⟩, hr⟩

theorem exists_inHalf : ∃ z : SeedList, inHalf z := by
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  obtain ⟨z, hz, -⟩ := list_of (countable_range d) hd.1 hd.2
  exact ⟨z, hz⟩

/-- **Dense visits pass to another list** whose seeds are visited once. -/
theorem visits_of {c : Curve} {z y : SeedList} (hc : c.denseVisits z) (hz : inHalf z) (hy : inHalf y)
    (h1 : ∀ i, ∃! t, t ∈ c.times (pt (y i))) : c.denseVisits y := by
  refine ⟨h1, N44_1Fin.Cod.dense_of_between fun a b ha hab hb => ?_⟩
  refine N44_1Fin.Cod.between hc hz hy (fun i => ?_) ha hab hb
  obtain ⟨t, ht⟩ := (h1 i).exists
  exact ⟨t, ht.1, ht.2⟩

theorem tour_ae (h1 : BranchStep) (h2 : SuffixStep) (hI : Inputs) {K : ℝ} {w : Word} {e : BoundaryList} (hK : narrow K) (hw : w.twoEnded K)
    (he : e.good) : ∀ᵐ g ∂w.field K, ∃ Z v, (boundaryTree K w e g).tours e Z v := by
  filter_upwards [h1 hI K w e hK hw he, h2 hI K w e hK hw he] with g g1 g2
  exact g1.tour he.2.1 he.2.2 g2 (fun _ => if_pos rfl) rfl

/-- The insertion exists for given lists. -/
theorem insert_ae (h1 : BranchStep) (h2 : SuffixStep) (h3 : PlaceStep) (h4 : DenseStep) (h5 : InsertStep) (hI : Inputs) {K : ℝ} {w : Word}
    {e : BoundaryList} {z : SeedList} (hK : narrow K) (hw : w.twoEnded K) (he : e.good) (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, ∃ X, tourInsertions K w g e z X ∧ X.denseVisits z := by
  filter_upwards [tour_ae h1 h2 hI hK hw he, h3 hI K w e z hK hw he hz, h4 hI K w e z hK hw he hz, h5 hI K w e z hK hw he hz]
    with g ⟨Z, v, hZ⟩ g3 g4 g5
  exact g5 Z v hZ (g3 Z v hZ).1 (g3 Z v hZ).2 (g4 Z v hZ)

theorem exists_tours (h1 : BranchStep) (h2 : SuffixStep) (h3 : PlaceStep) (h4 : DenseStep) (h5 : InsertStep) (h6 : ListStep)
    (h7 : UniqueStep) (h8 : MeasStep) (hI : Inputs) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.twoEnded K) : ∃ G : HGraph, Tours K w G := by
  obtain ⟨e, he⟩ := exists_good
  obtain ⟨z, hz⟩ := exists_inHalf
  obtain ⟨G, hG, h⟩ := h8 hI K w e z hK hw he hz (insert_ae h1 h2 h3 h4 h5 hI hK hw he hz)
  refine ⟨G, hG, fun e' he' z' hz' => ?_⟩
  -- a list with the seeds of both lists
  obtain ⟨y, hy, hr⟩ := list_of ((countable_range z).union (countable_range z')) (union_subset hz.1.1 hz'.1.1)
    (hz.1.2.trans (closure_mono subset_union_left))
  filter_upwards [h, h6 hI K w e z e' z' hK hw he hz he' hz', insert_ae h1 h2 h3 h4 h5 hI hK hw he hy, h6 hI K w e y e z hK hw he hy he hz]
    with g g1 g2 ⟨X, g3, g4⟩ g5
  have hsub : ∀ {u : SeedList}, inHalf u → range u ⊆ range y → X.denseVisits u := fun {u} hu hs => by
    refine visits_of g4 hy hu fun i => ?_
    obtain ⟨j, hj⟩ := hs (mem_range_self i)
    rw [← hj]; exact g4.1 j
  have e1 : G g = X := h7 K w g e z _ _ he hz g1.1 (g5 X g3) g1.2 (hsub hz (hr ▸ subset_union_left))
  exact ⟨g2 _ g1.1, e1 ▸ hsub hz' (hr ▸ subset_union_right)⟩

theorem jordan_of (h9 : ShapeStep) (h10 : ProjStep) (h11 : RecStep) (h12 : PhysStep) (hI : Inputs) {K : ℝ} {w : Word} (hK : narrow K)
    (hw : w.twoEnded K) {G : HGraph} (hG : Tours K w G) : jordanFilling K w G := by
  obtain ⟨e, he⟩ := exists_good
  have hF : FillingGraph K w G := ⟨hG.1, h11 hI K w G hK hw hG, h9 hI K w G hK hw hG, h10 hI K w G hK hw hG,
    fun z hz => (hG.2 e he z hz).mono fun _ h => h.2⟩
  exact ⟨hF, h12 hI K w G hK hw hF⟩

/-- **51.3 from the steps.** -/
theorem n51_3_steps (h1 : BranchStep) (h2 : SuffixStep) (h3 : PlaceStep) (h4 : DenseStep) (h5 : InsertStep) (h6 : ListStep)
    (h7 : UniqueStep) (h8 : MeasStep) (h9 : ShapeStep) (h10 : ProjStep) (h11 : RecStep) (h12 : PhysStep) (h13 : ChordStep) (h14 : ChordOne)
    (hI : Inputs) : Statement := by
  intro K w hK hw
  obtain ⟨e, he⟩ := exists_good
  obtain ⟨z, hz⟩ := exists_inHalf
  obtain ⟨G, hG⟩ := exists_tours h1 h2 h3 h4 h5 h6 h7 h8 hI hK hw
  have hT : toursBoundary K w (treeFill K w) := Classical.epsilon_spec (p := toursBoundary K w)
    ⟨G, jordan_of h9 h10 h11 h12 hI hK hw hG, fun e he z hz => (hG.2 e he z hz).mono fun _ h => h.1⟩
  have full : ∀ {G : HGraph}, toursBoundary K w G → Tours K w G := fun {G} h => ⟨h.1.1.1, fun e he z hz => by
    filter_upwards [h.2 e he z hz, h.1.1.2.2.2.2 z hz] with g g1 g2 using ⟨g1, g2⟩⟩
  refine ⟨hT, fun G hG' => ?_, fun hf => ?_⟩
  · filter_upwards [(full hG').2 e he z hz, (full hT).2 e he z hz] with g g1 g2
    exact h7 K w g e z _ _ he hz g1.1 g2.1 g1.2 g2.2
  · have hc : insertsInChord K w (insertedFill K w) := Classical.epsilon_spec (p := insertsInChord K w)
      ⟨treeFill K w, hT.1, h13 hI K w _ hK hw hf (full hT) hT.1⟩
    filter_upwards [(full hT).2 e he z hz, h13 hI K w _ hK hw hf (full hT) hT.1 z hz, hc.2 z hz, hc.1.1.2.2.2.2 z hz] with g g1 g2 g3 g4
    exact h14 K w g z _ _ hz g2 g3 g1.2 g4

end IGBlueprint.Lib.N51_3Fin
