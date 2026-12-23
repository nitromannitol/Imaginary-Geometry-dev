import IGBlueprint.Lib.N51_3FinVis
import IGBlueprint.Lib.N51_3FinUnq
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N51_3FinSfe
import IGBlueprint.Lib.N51_1Fin

/-!
# Node 51.3: the insertion does not depend on the lists

`tours_sub`: a tour for a list of targets is a tour for a smaller list. `seeds_ae`: the seeds can be changed. `listStep`: the insertion for a larger list of
targets is an insertion for both lists; insertions are unique.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc)

local notation "I" => unitInterval

/-! ### A smaller list of targets -/

section
variable {S S' : Set Sph} {B : Sph → Curve} {e e' : BoundaryList} {Z : Curve} {v : Curve → ℝ}

theorem Evt.up (hs : S ⊆ S') {A : Curve} (h : Evt S B A) : Evt S' B A := by
  obtain ⟨h1, i, hi⟩ := h
  exact ⟨h1, ⟨i, hs i.2.1, i.2.2⟩, hi⟩

/-- The events before a cut which grows along the smaller family. -/
theorem bf_eq (hs : S ⊆ S') {P : Curve} (hP : Grown S B P) : Bf S B P = Bf S' B P := by
  ext A
  refine ⟨fun h => ⟨h.1.up hs, h.2⟩, fun h => ⟨⟨h.1.1, ?_⟩, h.2⟩⟩
  obtain ⟨u, hu, rfl⟩ := strict_piece h.2
  exact hP.2 u hu

/-- **A tour for a larger list** is a tour for the smaller list. -/
theorem tours_sub (hs : S ⊆ S') (h : Rd S' B e' Z v) (he : range e = S) (hT : BTree S B) (hp : pole ∈ S)
    (hz : pt 0 ∈ S → B (pt 0) = Curve.const (pt 0)) (hsk : BoundaryTree.skeleton (fun n => B (e n)) = BoundaryTree.skeleton (fun n => B (e' n)))
    {P : ℕ → Curve} (hP : ∀ n, Grown S B (P n)) (hd : closure (range fun n => ps S' B v (P n)) = I) :
    BoundaryTree.tours (fun n => B (e n)) e Z v := by
  have heS : ∀ n, e n ∈ S := fun n => he ▸ mem_range_self n
  have ev : ∀ A ∈ BoundaryTree.events (fun n => B (e n)), Evt S B A := by
    rintro A ⟨hA, n, hn⟩
    refine ⟨hA, ⟨e n, heS n, fun e' => ?_⟩, hn⟩
    simp only [e'] at hn
    rw [hz (e' ▸ heS n)] at hn
    exact zero_not_half (prefix_const hn ▸ hA)
  have ve : ∀ A, Evt S B A → A ∈ BoundaryTree.events (fun n => B (e n)) := by
    rintro A ⟨hA, i, hi⟩
    obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := by rw [he]; exact i.2.1
    exact ⟨hA, n, by simp only [hn]; exact hi⟩
  have big : ∀ A ∈ BoundaryTree.events (fun n => B (e n)), A ∈ BoundaryTree.events (fun n => B (e' n)) := fun A hA => h.events.2 ((ev A hA).up hs)
  refine ⟨h.tour.1, h.tour.2.1.trans hsk.symm, fun A hA => h.val ((ev A hA).up hs), ?_, h.tour.2.2.2.2.1.mono fun A hA => big A hA, fun A hA A' hA' => ?_⟩
  · refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro _ ⟨A, hA, rfl⟩; exact (h.val ((ev A hA).up hs)).1
    · rw [← hd]
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨n, rfl⟩
      have h1 : ps S' B v (P n) = sSup (v '' Bf S B (P n)) := by unfold ps; rw [bf_eq hs (hP n)]
      show ps S' B v (P n) ∈ _
      rw [h1]
      refine closure_mono (image_mono fun A hA => ve A hA.1) (csSup_mem_closure ((hP n).ne hT) ?_)
      exact ⟨1, by rintro _ ⟨A, hA, rfl⟩; exact (h.val (hA.1.up hs)).1.2⟩
  · obtain ⟨a1, i, hi⟩ := ev A hA
    obtain ⟨a2, j, hj⟩ := ev A' hA'
    have n1 : A.finish ≠ pt 0 := fun e' => zero_not_half (e' ▸ a1)
    have n2 : A'.finish ≠ pt 0 := fun e' => zero_not_half (e' ▸ a2)
    rw [hT.earlier_iff hp hz he hi hj n1 n2, h.iff ((ev A hA).up hs) ((ev A' hA').up hs) (i := ⟨i, hs i.2.1, i.2.2⟩) (j := ⟨j, hs j.2.1, j.2.2⟩) hi hj]
    exact Iff.rfl

end

variable {K : ℝ} {w : Word}

/-- An insertion for a larger list of targets is an insertion for the smaller list. -/
theorem targets_ae (hI : Inputs) (hK : narrow K) (hw : w.twoEnded K) {e e' : BoundaryList} (he : e.good) (he' : e'.good) (hs : range e ⊆ range e')
    {z : SeedList} (hz : inHalf z) : ∀ᵐ g ∂w.field K, ∀ X, tourInsertions K w g e' z X → tourInsertions K w g e z X := by
  have hsk := (hI.2.2.1 K w e hK (two_branching hK.1 hw) he).1.2.2.2 e' he'
  filter_upwards [cel_ae hI hK hw he hz, cel_ae hI hK hw he' hz, lps_ae hI hK hw he hz, hsk, tour_ae branchStep (suffixStep branchStep) hI hK hw he]
    with g h1 h2 h3 h4 ⟨Z₀, v₀, h0⟩
  rintro X ⟨Z, v, T, a1, a2, a3, a4, a5, a6, a7⟩
  have hR := h2.rd he' a1
  have hG : ∀ i, Grown (range e) (fun v => targetBranch K w v g) (Fusion.past (fusedAt K w g (z i))) := fun i => h1.grown he h0 i
  have hpos : ∀ i, position (boundaryTree K w e' g) v (fusedAt K w g (z i)) =
      ps (range e') (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z i))) := fun i => h2.pos he' a1 i
  have h5 : position (boundaryTree K w e' g) v ∘ fusedAt K w g ∘ z =
      fun i => ps (range e') (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z i))) := funext hpos
  have h6 : closure (range fun i => ps (range e') (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z i)))) = I := h5 ▸ a3
  have hT : (boundaryTree K w e g).tours e Z v :=
    tours_sub (S := range e) (S' := range e') (B := fun v => targetBranch K w v g) (e := e) (e' := e') (P := fun i => Fusion.past (fusedAt K w g (z i)))
      hs hR rfl h1.tree he.2.1 (fun _ => if_pos rfl) h4 hG h6
  have hq : position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z = position (boundaryTree K w e' g) v ∘ fusedAt K w g ∘ z := by
    funext i
    simp only [Function.comp_apply, hpos i, h1.pos he hT i]
    unfold ps; rw [bf_eq hs (hG i)]
  refine ⟨Z, v, T, hT, a2, hq ▸ a3, fun i j => ?_, fun i => ?_, a6, hq ▸ a7⟩
  · have := a4 i j; rwa [hq]
  · obtain ⟨b1, b2, b3, b4⟩ := a5 i
    refine ⟨h3.dec i, b2, ?_, fun s hs => ?_⟩
    · rw [hq]; exact b3
    · rw [hq]; exact b4 s hs

/-- An insertion for a list of seeds is an insertion for each list of seeds. -/
theorem seeds_ae (hI : Inputs) (hK : narrow K) (hw : w.twoEnded K) {e : BoundaryList} (he : e.good) {z z' : SeedList} (hz : inHalf z) (hz' : inHalf z') :
    ∀ᵐ g ∂w.field K, ∀ X, tourInsertions K w g e z X → tourInsertions K w g e z' X := by
  have hb := two_branching hK.1 hw
  obtain ⟨-, h2, -⟩ := (hI.2.2.1 K w e hK hb he).1
  have h5 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (h2 (z' i) (mem_dense hz'.1 i)).2.2 (z j) (mem_dense hz.1 j)
  filter_upwards [lps_ae hI hK hw he hz, lps_ae hI hK hw he hz', cel_ae hI hK hw he hz', placeStep hI K w e z' hK hw he hz',
    denseStep hI K w e z' hK hw he hz', h5] with g L L' hC hP hD hS
  rintro X ⟨Z, v, T, a1, a2, a3, a4, a5, a6, a7⟩
  have hf : ∀ i, Fusion.cell (fusedAt K w g (z i)) = connectedComponentIn (half \ (boundaryTree K w e g).skeleton) (pt (z i)) := fun i =>
    (L.dec i).2.1.trans (face_eq (mem_dense hz.1 i) (L.off i))
  have hf' : ∀ i, Fusion.cell (fusedAt K w g (z' i)) = connectedComponentIn (half \ (boundaryTree K w e g).skeleton) (pt (z' i)) := fun i =>
    (L'.dec i).2.1.trans (face_eq (mem_dense hz'.1 i) (L'.off i))
  have hop : IsOpen (half \ (boundaryTree K w e g).skeleton) := N36_2Fin.isOpen_half.sdiff isClosed_closure
  -- a seed of one list in a cell of the other
  have near : ∀ {y : SeedList}, inHalf y → ∀ {C : Region} {q : ℂ}, C = connectedComponentIn (half \ (boundaryTree K w e g).skeleton) (pt q) → pt q ∈ C →
      ∃ j, pt (y j) ∈ C := fun {y} hy {C q} hC hq => by
    have hO : IsOpen (pt ⁻¹' C) := (hC ▸ hop.connectedComponentIn : IsOpen C).preimage OnePoint.continuous_coe
    have hqH : q ∈ H := by
      rw [hC] at hq
      obtain ⟨x, hx, e'⟩ := (connectedComponentIn_subset _ _ hq).1
      exact OnePoint.coe_injective e' ▸ hx
    obtain ⟨_, h1, j, rfl⟩ := mem_closure_iff.1 (hy.1.2 hqH) _ hO hq
    exact ⟨j, h1⟩
  have pos_eq : ∀ i j, pt (z j) ∈ Fusion.cell (fusedAt K w g (z' i)) →
      position (boundaryTree K w e g) v (fusedAt K w g (z' i)) = position (boundaryTree K w e g) v (fusedAt K w g (z j)) := fun i j hj => by
    have h6 := (hS i j hj).1.2.1
    unfold N51_3Fin.position
    rw [h6]
  refine ⟨Z, v, T, a1, a2, hD Z v a1, (hP Z v a1).2, fun i => ?_, a6, fun s hs r hr hsr hT => ?_⟩
  · obtain ⟨j, hj⟩ := near hz (hf' i) (L'.mem i)
    obtain ⟨h6, h7⟩ := hS i j hj
    have hc : Fusion.cell (fusedAt K w g (z' i)) = Fusion.cell (fusedAt K w g (z j)) := by
      show (Fusion.past _).atPoint _ = _
      rw [hf j, ← connectedComponentIn_eq (by have := hj; rwa [hf' i] at this)]
      exact hf' i
    obtain ⟨-, ⟨-, b1, b2, b3, b4⟩, b5, b6⟩ := a5 j
    refine ⟨L'.dec i, ⟨(L'.dec i).1, hc ▸ b1, ?_, ?_, ?_⟩, ((hP Z v a1).1 i).2, fun s hs => ?_⟩
    · show X.inBlock (Fusion.cell (fusedAt K w g (z' i))) = Fusion.block (fusedAt K w g (z' i))
      rw [hc]; exact b2.trans h7.symm
    · exact (congrArg Curve.start h7).trans (b3.trans (congrArg Curve.finish h6.2.1.symm))
    · exact (congrArg Curve.finish h7).trans (b4.trans (congrArg Curve.finish h6.2.1.symm))
    · simp only [Function.comp_apply]
      rw [pos_eq i j hj, hc]; exact b6 s hs
  · obtain ⟨j, hj⟩ := a7 s hs r hr hsr hT
    obtain ⟨i, hi⟩ := near hz' (hf j) (L.mem j)
    refine ⟨i, ?_⟩
    rw [← hj]
    refine pos_eq i j ?_
    rw [hf j] at hi
    rw [hf' i, ← connectedComponentIn_eq hi, ← hf j]; exact L.mem j

theorem exists_union {e e' : BoundaryList} (he : e.good) (he' : e'.good) : ∃ y : BoundaryList, y.good ∧ range e ⊆ range y ∧ range e' ⊆ range y := by
  refine ⟨fun n => if n % 2 = 0 then e (n / 2) else e' (n / 2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact he.1 (mem_range_self _)
    · exact he'.1 (mem_range_self _)
  · obtain ⟨n, hn⟩ := he.2.1
    exact ⟨2 * n, by simp [hn]⟩
  · refine he.2.2.trans (closure_mono ?_)
    rintro _ ⟨n, rfl⟩; exact ⟨2 * n, by simp⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨2 * n, by simp⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨2 * n + 1, ?_⟩
    have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp only [h1, if_false, h2]

/-- **The step `ListStep`.** -/
theorem listStep : ListStep := by
  intro hI K w e z e' z' hK hw he hz he' hz'
  obtain ⟨y, hy, h1, h2⟩ := exists_union he he'
  filter_upwards [insert_ae branchStep (suffixStep branchStep) placeStep denseStep insertStep hI hK hw hy hz, targets_ae hI hK hw he hy h1 hz,
    targets_ae hI hK hw he' hy h2 hz, seeds_ae hI hK hw he' hz hz', lps_ae hI hK hw he hz, placeStep hI K w e z hK hw he hz]
    with g ⟨X', a1, a2⟩ a3 a4 a5 a6 a7 X hX
  have h3 : X.denseVisits z := visits_of_tour a6 hz (fun Z v hZ => (a7 Z v hZ).1) hX
  have h4 : X = X' := uniqueStep K w g e z X X' he hz hX (a3 X' a1) h3 a2
  rw [h4]; exact a5 X' (a4 X' a1)

end IGBlueprint.Lib.N51_3Fin
