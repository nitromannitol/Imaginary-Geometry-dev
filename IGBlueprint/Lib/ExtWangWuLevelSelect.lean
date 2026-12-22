import InteractingSLE.Spec.Sec7.Lemma71KChart

/-! # Wall pair charts through a prescribed point

For each index `k` there is a canonical wall-pair chart whose pocket is the one through `e k`
whenever `e k` lies between the walls. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open QuantumZipper (H)
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71K InteractingSLE.Sec7.Lemma71Pin

theorem exists_wallPairChart_at {e : ℕ → ℂ} (he : DenseRange e) (k : ℕ) :
    ∃ (Cw : WallPair → Set ℂ) (Np : WallPair → ℕ) (Nx Ny : ℕ → WallPair → ℕ)
      (cw : WallPair → Chart), IsWallPairChart e Cw Np Nx Ny cw ∧
      ∀ x : WallPair, IsBetweenPt (range x.1.2) (range x.1.1) (e k) →
        Cw x = connectedComponentIn (H \ closure (range x.1.2 ∪ range x.1.1)) (e k) := by
  classical
  obtain ⟨C₀, N₀, hN₀, hC₀, hCm₀, hNC₀, hbet₀⟩ := exists_measurable_pocketDomain
    (R := fun x : WallPair => x.1.2) (L := fun x : WallPair => x.1.1) (fun x => x.2.2.1)
    (fun x => x.2.1) (fun x => x.2.2.2.2) (fun x => x.2.2.2.1) measurable_wallPair_right
    measurable_wallPair_left he
  set B : Set WallPair := {x | IsBetweenPt (range x.1.2) (range x.1.1) (e k)} with hB
  have hBm : MeasurableSet B := measurableSet_isBetweenPt (R := fun x : WallPair => x.1.2)
    (L := fun x : WallPair => x.1.1) (fun x => x.2.2.1) (fun x => x.2.1) measurable_wallPair_right
    measurable_wallPair_left (e k)
  set U : WallPair → Set ℂ :=
    fun x => if x ∈ B then H \ closure (range x.1.2 ∪ range x.1.1) else univ with hU
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    by_cases hx : x ∈ B
    · simp only [hU, hx, ↓reduceIte]
      exact QuantumZipper.isOpen_H.sdiff isClosed_closure
    · simp only [hU, hx, ↓reduceIte]
      exact isOpen_univ
  have hUm : ∀ (c : ℂ) (r : ℝ), MeasurableSet {x | closedBall c r ⊆ U x} := by
    intro c r
    have e' : {x | closedBall c r ⊆ U x} =
        (B ∩ {x | closedBall c r ⊆ H \ closure (range x.1.2 ∪ range x.1.1)}) ∪ Bᶜ := by
      ext x
      by_cases hx : x ∈ B <;> simp [hU, hx]
    rw [e']
    exact (hBm.inter (measurableSet_closedBall_subset_H_diff_closure
      (R := fun x : WallPair => x.1.2) (L := fun x : WallPair => x.1.1) (fun x => x.2.2.1)
      (fun x => x.2.1) measurable_wallPair_right measurable_wallPair_left c r)).union hBm.compl
  have hpU : ∀ x, e ((fun _ : WallPair => k) x) ∈ U x := fun x => by
    by_cases hx : x ∈ B
    · simp only [hU, hx, ↓reduceIte]
      exact mem_H_diff_closure_of_isBetweenPt hx
    · simp only [hU, hx, ↓reduceIte, mem_univ]
  set C : WallPair → Set ℂ := fun x => if x ∈ B then connectedComponentIn (U x) (e k) else C₀ x
    with hC
  set N : WallPair → ℕ := fun x => if x ∈ B then k else N₀ x with hN
  have hNm : Measurable N := Measurable.ite hBm measurable_const hN₀
  have hCB : ∀ x ∈ B, C x = connectedComponentIn (H \ closure (range x.1.2 ∪ range x.1.1)) (e k) := by
    intro x hx
    simp only [hC, hU, hx, ↓reduceIte]
  have hCp : ∀ x, IsOpen (C x) ∧ IsConnected (C x) ∧ IsSimplyConnected (C x) ∧ C x ⊆ H := by
    intro x
    by_cases hx : x ∈ B
    · have hpU' := mem_H_diff_closure_of_isBetweenPt hx
      rw [hCB x hx]
      exact ⟨(QuantumZipper.isOpen_H.sdiff isClosed_closure).connectedComponentIn,
        isConnected_connectedComponentIn_iff.2 hpU',
        isSimplyConnected_connectedComponentIn_closure x.2.2.1 x.2.1 x.2.2.2.2 x.2.2.2.1 hpU',
        (connectedComponentIn_subset _ _).trans sdiff_subset⟩
    · simp only [hC, hx, ↓reduceIte]
      exact hC₀ x
  have hCm : ∀ (z : ℂ) (r : ℝ), MeasurableSet {x | closedBall z r ⊆ C x} := by
    intro z r
    have hc := Lemma71E.measurableSet_closedBall_subset_component hUo hUm
      (measurable_const (a := k)) hpU z r
    have e' : {x | closedBall z r ⊆ C x} =
        (B ∩ {x | closedBall z r ⊆ connectedComponentIn (U x) (e k)}) ∪
          (Bᶜ ∩ {x | closedBall z r ⊆ C₀ x}) := by
      ext x
      by_cases hx : x ∈ B <;> simp [hC, hx]
    rw [e']
    exact (hBm.inter hc).union (hBm.compl.inter (hCm₀ z r))
  have hNC : ∀ x, e (N x) ∈ C x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hN, hx, ↓reduceIte]
      rw [hCB x hx]
      exact mem_connectedComponentIn (mem_H_diff_closure_of_isBetweenPt hx)
    · simp only [hN, hC, hx, ↓reduceIte]
      exact hNC₀ x
  have hbet : ∀ x : WallPair, (∃ j, IsBetweenPt (range x.1.2) (range x.1.1) (e j)) →
      IsBetweenPt (range x.1.2) (range x.1.1) (e (N x)) ∧
        C x = connectedComponentIn (H \ closure (range x.1.2 ∪ range x.1.1)) (e (N x)) := by
    intro x hj
    by_cases hx : x ∈ B
    · simp only [hN, hx, ↓reduceIte]
      exact ⟨hx, hCB x hx⟩
    · simp only [hN, hC, hx, ↓reduceIte]
      exact hbet₀ x hj
  obtain ⟨Nx, Ny, cw, hNx, hNy, hNxC, hNyC, hconf, hdom, hbij, -, hfm, hlm, hlc, hL, hnorm, huniq,
    hmark⟩ := exists_markedPocketChart hCp hCm he hNm hNC (R := fun x : WallPair => x.1.2)
      (fun x => x.2.2.1) measurable_wallPair_right
  exact ⟨C, N, Nx, Ny, cw, ⟨he, hNm, hNx, hNy, hCp, hCm, hNC, hNxC, hNyC, hbet, hconf, hdom, hbij,
    hfm, hlm, hlc, hL, hnorm, huniq, hmark⟩, hCB⟩

end IGBlueprint.Lib.ExtWangWuLevel
