import IGBlueprint.Lib.N51_3FinDsy
import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N51_1FinAsm
import IGBlueprint.Lib.N51_1FinTreGeo

/-!
# Node 51.3: the cells in the tour

`placeStep`: the tour is at the end of the cut at the position of a cell; two cells have the same position only if they are equal.
`denseStep`: the positions of the cells are dense.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Cut)

local notation "I" => unitInterval

/-- What is used of the cuts at one field. -/
structure Cel (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) : Prop where
  cut : ∀ i, Cut (targetBranch K w (pt (z i)) g) (Fusion.past (fusedAt K w g (z i))) (z i)
  split : ∀ i m, (targetBranch K w (e m) g).toSplit half (e m) (pt (z i)) = (targetBranch K w (pt (z i)) g).toSplit half (e m) (pt (z i))
  same : ∀ i j, Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g (z j)) ↔ Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g (z j))
  pops : ∀ v ∈ range e, v ≠ pt 0 → Pops (targetBranch K w v g) v
  tree : BTree (range e) fun v => targetBranch K w v g
  area : volume (H ∩ pt ⁻¹' (boundaryTree K w e g).skeleton) = 0

theorem mem_dense {z : ℕ → ℂ} (hz : denseList hWin z) (i : ℕ) : z i ∈ H := hz.1 (mem_range_self i)

theorem cel_ae (hI : Inputs) {K : ℝ} {w : Word} {e : BoundaryList} {z : SeedList} (hK : narrow K) (hw : w.twoEnded K) (he : e.good) (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, Cel K w g e z := by
  have hb := two_branching hK.1 hw
  obtain ⟨h1, h2, -⟩ := (hI.2.2.1 K w e hK hb he).1
  have h3 : ∀ᵐ g ∂w.field K, ∀ v ∈ range e, v ≠ pt 0 → Pops (targetBranch K w v g) v :=
    (ae_ball_iff (countable_range e)).2 fun v hv => by
      by_cases h : v = pt 0
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [branch_pops hK hw (he.1 hv) h] with g hg _ using hg
  have h4 := ae_all_iff.2 fun i => N51_1Fin.Tre.list_ae hI.1 hK hb he (mem_dense hz.1 i)
  have h5 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (h2 (z i) (mem_dense hz.1 i)).2.2 (z j) (mem_dense hz.1 j)
  have h6 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => N51_1Fin.cell_of_past hI.1 hK hb (mem_dense hz.1 i) (mem_dense hz.1 j)
  filter_upwards [h1, h3, h4, h5, h6, branchStep hI K w e hK hw he] with g a1 a3 a4 a5 a6 a7
  refine ⟨fun i => (a4 i).1, fun i m => (a4 i).2 m, fun i j => ⟨fun h => ?_, fun h => ?_⟩, a3, a7, a1⟩
  · exact a6 i j h
  · refine (a5 i j ?_).1.2.1
    have := (a4 j).1.mem
    show pt (z j) ∈ Fusion.cell (fusedAt K w g (z i))
    rw [h]; exact this

variable {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {Z : Curve} {v : Curve → ℝ}

theorem Cel.rd (h : Cel K w g e z) (he : e.good) (hT : (boundaryTree K w e g).tours e Z v) :
    Rd (range e) (fun v => targetBranch K w v g) e Z v :=
  ⟨h.tree, he.2.1, he.2.2, fun _ => if_pos rfl, rfl, hT⟩

theorem Cel.grown (h : Cel K w g e z) (he : e.good) (hT : (boundaryTree K w e g).tours e Z v) (i : ℕ) :
    Grown (range e) (fun v => targetBranch K w v g) (Fusion.past (fusedAt K w g (z i))) := grown_of (h.rd he hT) he (h.cut i) (h.split i)

theorem Cel.pos (h : Cel K w g e z) (he : e.good) (hT : (boundaryTree K w e g).tours e Z v) (i : ℕ) :
    position (boundaryTree K w e g) v (fusedAt K w g (z i)) =
      ps (range e) (fun v => targetBranch K w v g) v (Fusion.past (fusedAt K w g (z i))) := (h.rd he hT).position _

/-- An open set contains a seed off the branches. -/
theorem Cel.seed (h : Cel K w g e z) (hz : inHalf z) {O : Set Sph} (hO : IsOpen O) (hOn : O.Nonempty) (hOs : O ⊆ half) :
    ∃ n, pt (z n) ∈ O ∧ pt (z n) ∉ (boundaryTree K w e g).skeleton := by
  set Q := (boundaryTree K w e g).skeleton
  have hQ : IsClosed Q := isClosed_closure
  have h1 : IsOpen (pt ⁻¹' (O \ Q)) := (hO.sdiff hQ).preimage OnePoint.continuous_coe
  have h2 : (pt ⁻¹' (O \ Q)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have h3 : pt ⁻¹' O ⊆ H ∩ pt ⁻¹' Q := fun x hx => by
      obtain ⟨y, hy, e'⟩ := hOs hx
      refine ⟨OnePoint.coe_injective e' ▸ hy, ?_⟩
      by_contra h4
      exact (Set.ext_iff.1 hn x).1 ⟨hx, h4⟩
    obtain ⟨x, hx⟩ := hOn
    obtain ⟨y, hy, rfl⟩ := hOs hx
    exact ((hO.preimage OnePoint.continuous_coe).measure_pos volume ⟨y, hx⟩).ne' (measure_mono_null h3 h.area)
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy, e'⟩ := hOs hx.1
  have hxH : x ∈ H := OnePoint.coe_injective e' ▸ hy
  obtain ⟨_, h5, n, rfl⟩ := mem_closure_iff.1 (hz.1.2 hxH) _ h1 hx
  exact ⟨n, h5.1, h5.2⟩

theorem Cel.off (h : Cel K w g e z) {x : Sph} (hx : x ∉ (boundaryTree K w e g).skeleton) (i : Lab (range e)) : x ∉ (targetBranch K w i g).trace := by
  obtain ⟨n, hn⟩ := i.2.1
  intro h'
  refine hx (subset_closure (Or.inr (mem_iUnion.2 ⟨n, ?_⟩)))
  show x ∈ (targetBranch K w (e n) g).trace
  rwa [hn]

/-- **The position of a cell.** -/
theorem placeStep : PlaceStep := by
  intro hI K w e z hK hw he hz
  filter_upwards [cel_ae hI hK hw he hz] with g h Z v hT
  have hR := h.rd he hT
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [Function.comp_apply, h.pos he hT i]
    exact hR.place (h.grown he hT i)
  · simp only [Function.comp_apply, h.pos he hT i, h.pos he hT j]
    rw [← h.same i j]
    exact ⟨hR.place_inj (h.grown he hT i) (h.grown he hT j), fun e' => by rw [e']⟩

/-- **The cells are dense in the tour.** -/
theorem denseStep : DenseStep := by
  intro hI K w e z hK hw he hz
  filter_upwards [cel_ae hI hK hw he hz] with g h Z v hT
  have hR := h.rd he hT
  have := hR.dense he (fun i => h.pops i i.2.1 i.2.2) (fun O h1 h2 h3 => by
    obtain ⟨n, h4, h5⟩ := h.seed hz h1 h2 h3
    exact ⟨n, h4, h.off h5⟩) h.cut h.split
  rw [← this]
  congr 2
  funext i
  exact h.pos he hT i

end IGBlueprint.Lib.N51_3Fin
