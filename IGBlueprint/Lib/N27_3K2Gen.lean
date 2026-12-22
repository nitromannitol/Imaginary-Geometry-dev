import IGBlueprint.Lib.N27_3FinBkB
import IGBlueprint.Lib.N30_2FinCell

/-!
# Node 27.3, piece K2: measurable readings and walls

`exists_read`: a function which is measurable in the parameter at each point is read measurably at a
measurable point, wherever it is continuous there. `exists_cell_pair`: the normalized disk map of a cell
together with its inverse, both measurable in the wall. `wall`: a closed preconnected set together with
those of two measurable connected pieces which meet it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K2

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N30_2Fin (cell cellOK cell' measurableSet_cellOK isOpen_cell isSimplyConnected_cell
  cell_subset measurableSet_closedBall_subset_cell)
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

section Gen

variable {X : Type*} [MeasurableSpace X]

/-- **Reading at a moving point.** -/
theorem exists_read {G : X → ℂ → ℂ} (hG : ∀ w, Measurable fun x => G x w) {w : X → ℂ} (hw : Measurable w) :
    ∃ g : X → ℂ, Measurable g ∧ ∀ x, ContinuousAt (G x) (w x) → g x = G x (w x) := by
  let s := hw.stronglyMeasurable.approx
  refine ⟨fun x => limUnder atTop fun n => G x (s n x), ?_, fun x hx => ?_⟩
  · exact (StronglyMeasurable.limUnder fun n =>
      ((s n).measurable_bind (fun b x => G x b) hG).stronglyMeasurable).measurable
  · exact (hx.tendsto.comp (hw.stronglyMeasurable.tendsto_approx x)).limUnder_eq

open scoped ComplexOrder in
/-- The normalized disk map of a cell and its inverse, measurable in the wall. -/
theorem exists_cell_pair {K : X → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c : ℂ) :
    ∃ F φ : X → ℂ → ℂ, (∀ z, Measurable fun x => F x z) ∧ (∀ z, Measurable fun x => φ x z) ∧
      ∀ x ∈ cellOK q s c K, DiskMap (cell q s c (K x)) (F x) (φ x) := by
  have hOKm := measurableSet_cellOK hKcl hK q s c
  have hcase : ∀ x, x ∈ cellOK q s c K → cell' q s c K x = cell q s c (K x) := fun x hx => ite_eq_left hx
  have hcase' : ∀ x, x ∉ cellOK q s c K → cell' q s c K x = ball c 1 := fun x hx => ite_eq_right hx
  have hprops : ∀ x, IsOpen (cell' q s c K x) ∧ IsConnected (cell' q s c K x) ∧
      IsSimplyConnected (cell' q s c K x) ∧ cell' q s c K x ≠ univ ∧ c ∈ cell' q s c K x := by
    intro x
    by_cases hx : x ∈ cellOK q s c K
    · rw [hcase x hx]
      refine ⟨isOpen_cell (hKcl x), isConnected_connectedComponentIn_iff.2 hx.1,
        isSimplyConnected_cell (hKcl x) (hKc x) (fun h => hx.2 (h.trans ball_subset_closedBall)) hx.1,
        fun h => ?_, mem_connectedComponentIn hx.1⟩
      exact hx.2 fun z hz => absurd hz ((cell_subset q s c (K x) (h ▸ mem_univ z)).2)
    · rw [hcase' x hx]
      refine ⟨isOpen_ball, ⟨⟨c, mem_ball_self one_pos⟩, (convex_ball c 1).isPreconnected⟩,
        isSimplyConnected_ball c one_pos, fun h => ?_, mem_ball_self one_pos⟩
      have : c + 1 ∈ ball c 1 := h ▸ mem_univ _
      simp at this
  have hmeas : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | closedBall a t ⊆ cell' q s c K x} := by
    intro a t
    have he : {x | closedBall a t ⊆ cell' q s c K x} =
        (cellOK q s c K ∩ {x | closedBall a t ⊆ cell q s c (K x)}) ∪
          ((cellOK q s c K)ᶜ ∩ {_x : X | closedBall a t ⊆ ball c 1}) := by
      ext x
      by_cases hx : x ∈ cellOK q s c K
      · simp only [mem_ofPred_eq, hcase x hx, mem_union, mem_inter_iff, hx, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
      · simp only [mem_ofPred_eq, hcase' x hx, mem_union, mem_inter_iff, hx, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or]
    rw [he]
    exact (hOKm.inter (measurableSet_closedBall_subset_cell hKcl hK q s c a t)).union
      (hOKm.compl.inter (MeasurableSet.const _))
  obtain ⟨F, hF, hFm, -⟩ := exists_measurable_normalizedRiemannMap (fun x => (hprops x).1)
    (fun x => (hprops x).2.1) (fun x => (hprops x).2.2.1) (fun x => (hprops x).2.2.2.1)
    (fun x => (hprops x).2.2.2.2) hmeas
  obtain ⟨φ, hφ, -, hφm⟩ := exists_measurable_normalizedChart (fun x => (hprops x).1)
    (fun x => (hprops x).2.1) (fun x => (hprops x).2.2.1) (fun x => (hprops x).2.2.2.1)
    (fun x => (hprops x).2.2.2.2) hmeas
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hl : ∀ x, ∀ w ∈ ball (0 : ℂ) 1, φ x (F x w) = w := by
    intro x w hw
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hF x
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hφ x
    have hda : HasDerivAt (F x) (deriv (F x) 0) 0 :=
      (f1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hdb : HasDerivAt (φ x) (deriv (φ x) c) (F x 0) := by
      rw [f3]
      exact (g1.differentiableAt ((hprops x).1.mem_nhds (hprops x).2.2.2.2)).hasDerivAt
    have hd := (hdb.comp 0 hda).deriv
    have hpos : 0 < deriv (φ x ∘ F x) 0 := by rw [hd]; exact mul_pos g4 f4
    have hp := Complex.pos_iff.1 hpos
    exact isConformalBijection_unique_of_deriv_pos isOpen_ball h0 (φ := φ x ∘ F x) (ψ := id)
      ⟨g1.comp f1 f2.mapsTo, g2.comp f2⟩ ⟨differentiableOn_id, bijOn_id _⟩
      (by rw [Function.comp_apply, f3, g3]) rfl hp.1 hp.2.symm
      (by rw [deriv_id]; exact one_pos) (by rw [deriv_id]; rfl) hw
  classical
  refine ⟨fun x z => if z ∈ ball (0 : ℂ) 1 then F x z else 0, φ, fun z => ?_, hφm, fun x hx => ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, ite_true]; exact hFm z hz
    · simp only [hz, ite_false]; exact measurable_const
  · rw [← hcase x hx]
    have hE : EqOn (fun z => if z ∈ ball (0 : ℂ) 1 then F x z else 0) (F x) (ball 0 1) :=
      fun z hz => ite_eq_left hz
    obtain ⟨⟨f1, f2⟩, -⟩ := hF x
    exact diskMap_of (hprops x).1 (f1.congr hE) (f2.congr hE.symm)
      fun w hw => (congrArg (φ x) (hE hw)).trans (hl x w hw)

/-! ### Walls -/

theorem meas_closure {K : X → Set ℂ} (hK : ∀ C, IsCompact C → MeasurableSet {x | Disjoint C (K x)})
    {C : Set ℂ} (hC : IsCompact C) : MeasurableSet {x | Disjoint C (closure (K x))} := by
  have he : {x | Disjoint C (closure (K x))} =
      ⋃ n : ℕ, {x | Disjoint (cthickening (1 / ((n : ℝ) + 1)) C) (K x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨δ, hδ, hd⟩ := h.exists_cthickenings hC isClosed_closure
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, hd.mono (cthickening_mono hn.le _) (subset_closure.trans (self_subset_cthickening _))⟩
    · rintro ⟨n, hn⟩
      have h1 : Disjoint (thickening (1 / ((n : ℝ) + 1)) C) (closure (K x)) :=
        (hn.mono_left (thickening_subset_cthickening _ _)).closure_right isOpen_thickening
      exact h1.mono_left (self_subset_thickening (by positivity) _)
  rw [he]
  exact MeasurableSet.iUnion fun n => hK _ hC.cthickening

theorem meas_meets {K : X → Set ℂ} (hK : ∀ C, IsCompact C → MeasurableSet {x | Disjoint C (K x)})
    {B : Set ℂ} (hB : IsClosed B) : MeasurableSet {x | (closure (K x) ∩ B).Nonempty} := by
  have he : {x | (closure (K x) ∩ B).Nonempty} =
      ⋃ n : ℕ, {x | Disjoint (B ∩ closedBall 0 n) (closure (K x))}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_disjoint_iff]
    constructor
    · rintro ⟨z, hz, hzB⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, z, ⟨hzB, mem_closedBall_zero_iff.2 hn⟩, hz⟩
    · rintro ⟨n, z, hz, hz'⟩
      exact ⟨z, hz', hz.1⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (meas_closure hK ((isCompact_closedBall 0 _).inter_left hB)).compl

open Classical in
/-- The closure of `A`, if it meets `B`. -/
def piece (B A : Set ℂ) : Set ℂ := if (closure A ∩ B).Nonempty then closure A else ∅

theorem piece_eq {B A : Set ℂ} (h : (closure A ∩ B).Nonempty) : piece B A = closure A := ite_eq_left h

theorem piece_ne {B A : Set ℂ} (h : ¬ (closure A ∩ B).Nonempty) : piece B A = ∅ := ite_eq_right h

theorem isClosed_piece (B A : Set ℂ) : IsClosed (piece B A) := by
  by_cases h : (closure A ∩ B).Nonempty
  · rw [piece_eq h]; exact isClosed_closure
  · rw [piece_ne h]; exact isClosed_empty

theorem join_piece {B B' A : Set ℂ} (hB : IsPreconnected B') (hBB : B ⊆ B') (hA : IsPreconnected A) :
    IsPreconnected (B' ∪ piece B A) := by
  by_cases h : (closure A ∩ B).Nonempty
  · rw [piece_eq h]
    obtain ⟨z, h1, h2⟩ := h
    exact hB.union z (hBB h2) h1 hA.closure
  · rw [piece_ne h, union_empty]; exact hB

theorem meas_piece {K : X → Set ℂ} (hK : ∀ C, IsCompact C → MeasurableSet {x | Disjoint C (K x)})
    {B : Set ℂ} (hB : IsClosed B) {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {x | Disjoint C (piece B (K x))} := by
  have he : {x | Disjoint C (piece B (K x))} =
      {x | (closure (K x) ∩ B).Nonempty}ᶜ ∪ {x | Disjoint C (closure (K x))} := by
    ext x
    by_cases h : (closure (K x) ∩ B).Nonempty
    · simp only [mem_ofPred_eq, piece_eq h, mem_union, mem_compl_iff, h, not_true, false_or]
    · simp only [mem_ofPred_eq, piece_ne h, mem_union, mem_compl_iff, h, not_false_iff, true_or,
        disjoint_empty]
  rw [he]
  exact (meas_meets hK hB).compl.union (meas_closure hK hC)

/-- A closed set with two pieces. -/
def wall (B A₀ A₁ : Set ℂ) : Set ℂ := (B ∪ piece B A₀) ∪ piece B A₁

theorem isClosed_wall {B : Set ℂ} (hB : IsClosed B) (A₀ A₁ : Set ℂ) : IsClosed (wall B A₀ A₁) :=
  (hB.union (isClosed_piece _ _)).union (isClosed_piece _ _)

theorem isPreconnected_wall {B A₀ A₁ : Set ℂ} (hB : IsPreconnected B) (h₀ : IsPreconnected A₀)
    (h₁ : IsPreconnected A₁) : IsPreconnected (wall B A₀ A₁) :=
  join_piece (join_piece hB subset_rfl h₀) subset_union_left h₁

theorem meas_wall {K₀ K₁ : X → Set ℂ} (h₀ : ∀ C, IsCompact C → MeasurableSet {x | Disjoint C (K₀ x)})
    (h₁ : ∀ C, IsCompact C → MeasurableSet {x | Disjoint C (K₁ x)})
    {B : Set ℂ} (hB : IsClosed B) {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {x | Disjoint C (wall B (K₀ x) (K₁ x))} := by
  have he : {x | Disjoint C (wall B (K₀ x) (K₁ x))} =
      ({_x : X | Disjoint C B} ∩ {x | Disjoint C (piece B (K₀ x))}) ∩ {x | Disjoint C (piece B (K₁ x))} := by
    ext x
    simp only [wall, disjoint_union_right, mem_inter_iff, mem_ofPred_eq]
  rw [he]
  exact ((MeasurableSet.const _).inter (meas_piece h₀ hB hC)).inter (meas_piece h₁ hB hC)

end Gen

end IGBlueprint.Lib.N27_3K2
