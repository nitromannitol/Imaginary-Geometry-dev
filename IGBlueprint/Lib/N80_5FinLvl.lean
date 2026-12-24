import IGBlueprint.Lib.N80_5FinLvlExt

/-! # Node 80.5: the words of the open pieces, once

All definitions which the texts of `LevelStubs`, `LevelApproach`, `GroundedReading`, `MeanLimit` (in
`N80_5FinLvlExt`) and `GrowsSome`, `GrowthVersion`, `MarkedNull` (here) need, with the names and words of
the other group's `80.5/Root80_5Growth.lean`. The rational discs and the field code of this file are the
ones of `Lib.N79_1CrossSets` and `Lib.N79_1FieldCode`, word for word, under other names. -/

set_option autoImplicit false

/-! ## The growth of a cut as a function of the coded field -/

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper
open scoped NNReal ENNReal Real Classical

abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ Metric.ball (centre i) (i.2 : ℝ) ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

def block (l : List Disc) : TopologicalSpace.Compacts ℂ :=
  ⟨⋃ i ∈ {i | i ∈ l}, disc i, (List.finite_toSet l).isCompact_biUnion fun _ _ => isCompact_closedBall _ _⟩

open scoped Distributions in
def denseTest (l : List Disc) : ℕ → 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
  Classical.choose (TopologicalSpace.exists_dense_seq 𝓓^{⊤}_{block l}(ℂ, ℝ))

abbrev FieldCode := List Disc × ℕ → ℝ

open scoped Classical in
def code (U : Window) (h : Fld U) : FieldCode := fun j =>
  if hj : (block j.1 : Set ℂ) ⊆ U then h (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) else 0

theorem exists_block {U : Set ℂ} (hU : IsOpen U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ l : List Disc, C ⊆ block l ∧ (block l : Set ℂ) ⊆ U := by
  have h : ∀ x : C, ∃ i : Disc, (x : ℂ) ∈ Metric.ball (centre i) (i.2 : ℝ) ∧ disc i ⊆ U := fun x =>
    exists_disc hU (hCU x.2)
  choose i hi hiU using h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Metric.ball (centre (i x)) ((i x).2 : ℝ))
    (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  refine ⟨t.toList.map i, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_biUnion (x := i y) ?_ (Metric.ball_subset_closedBall hxy)
    exact List.mem_map_of_mem (Finset.mem_toList.2 hy)
  · refine iUnion₂_subset fun k hk => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hk
    exact hiU y

/-- PIECE `GrowsSome` (a clause of node 79.1). -/
def GrowsSome (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- PIECE `GrowthVersion`. Under a finite law of good cuts and levels, the grown cut is a Borel function
of the cut, the level and the coded field. -/
def GrowthVersion (p : PairParameters) : Prop :=
  ∀ R : Measure (AnnularCut × ℝ), IsFiniteMeasure R →
    (∀ᵐ z ∂R, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    ∃ G : (AnnularCut × ℝ) × FieldCode → AnnularCut, Measurable G ∧
      ∀ᵐ z ∂R, ∀ᵐ h ∂z.1.gaussian p,
        G (z, code z.1.window h) = z.1.unselectedGrowth p z.2 h

/-- PIECE `MarkedNull`: the marked cuts are universally measurable. -/
def MarkedNull : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → NullMeasurableSet {J : AnnularCut | J.marked} μ

end IGBlueprint.Root80_5

end
