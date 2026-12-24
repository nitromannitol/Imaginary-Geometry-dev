import IGBlueprint.Lib.N11_4ClearBorel
import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N10_6Boxes

/-! # Node 11.4: conditions at all points of a compact set are Borel

`all_pos`: for a measurable family of functions, continuous on a compact set, positivity on the whole set is a Borel condition on the parameter.
`never_eq`: so is the condition that two points of the sphere never agree. `rows`, `rail`, `core`: compact sets which exhaust the closed rectangle,
its two long sides, and the half plane. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tbo

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

section
variable {X E : Type} [MeasurableSpace X] [TopologicalSpace E] [SecondCountableTopology E] {R : Set X} {S : Set E}

/-- A countable set which is dense in `S` and lies in `S`. -/
theorem dense_part (S : Set E) : ∃ D ⊆ S, D.Countable ∧ S ⊆ closure D := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D, by rintro _ ⟨u, -, rfl⟩; exact u.2, hD.image _, fun u hu => ?_⟩
  have h := image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem Subtype.val (hd ⟨u, hu⟩))
  exact h

omit [SecondCountableTopology E] in
/-- A closed condition on a continuous picture holds on `S` if it holds on a dense part. -/
theorem of_dense {Y : Type} [TopologicalSpace Y] {f : E → Y} {D : Set E} {C : Set Y} (hf : ContinuousOn f S) (hD : D ⊆ S) (hS : S ⊆ closure D)
    (hC : IsClosed C) (h : ∀ u ∈ D, f u ∈ C) : ∀ u ∈ S, f u ∈ C := fun u hu => by
  have := ((hf u hu).mono hD).mem_closure (hS hu) h
  rwa [hC.closure_eq] at this

/-- **Positivity on a compact set** is a Borel condition. -/
theorem all_pos (hR : MeasurableSet R) (hS : IsCompact S) {φ : X → E → ℝ} (hm : ∀ u ∈ S, Measurable fun x => φ x u) (hc : ∀ x ∈ R, ContinuousOn (φ x) S) :
    MeasurableSet {x | x ∈ R ∧ ∀ u ∈ S, 0 < φ x u} := by
  obtain ⟨D, hDS, hDc, hSD⟩ := dense_part S
  have e : {x | x ∈ R ∧ ∀ u ∈ S, 0 < φ x u} = R ∩ ⋃ m : ℕ, ⋂ u ∈ D, {x | 1 / ((m : ℝ) + 1) ≤ φ x u} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hx => ⟨fun h => ?_, fun ⟨m, h⟩ u hu => ?_⟩
    · rcases S.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, fun u hu => absurd (hDS hu) (h0 ▸ notMem_empty u)⟩
      · obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn h0 (hc x hx)
        obtain ⟨m, h1⟩ := exists_nat_one_div_lt (h v hv)
        exact ⟨m, fun u hu => h1.le.trans (hmin (hDS hu))⟩
    · exact (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le (of_dense (hc x hx) hDS hSD isClosed_Ici h u hu)
  rw [e]
  exact hR.inter (MeasurableSet.iUnion fun m => MeasurableSet.biInter hDc fun u hu => measurableSet_le measurable_const (hm u (hDS hu)))

/-- A closed picture: the condition that all points of `S` go to the closed set `C x` is Borel. -/
theorem all_closed (hR : MeasurableSet R) {W : X → E → Sph} (hc : ∀ x ∈ R, ContinuousOn (W x) S) {C : X → Set Sph} (hC : ∀ x ∈ R, IsClosed (C x))
    (hm : ∀ u ∈ S, MeasurableSet {x | x ∈ R ∧ W x u ∈ C x}) : MeasurableSet {x | x ∈ R ∧ ∀ u ∈ S, W x u ∈ C x} := by
  obtain ⟨D, hDS, hDc, hSD⟩ := dense_part S
  have e : {x | x ∈ R ∧ ∀ u ∈ S, W x u ∈ C x} = R ∩ ⋂ u ∈ D, {x | x ∈ R ∧ W x u ∈ C x} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun hx => ⟨fun h u hu => ⟨hx, h u (hDS hu)⟩, fun h => of_dense (hc x hx) hDS hSD (hC x hx) fun u hu => (h u hu).2⟩
  rw [e]
  exact hR.inter (MeasurableSet.biInter hDc fun u hu => hm u (hDS hu))

/-- **A picture of a compact set misses a point**: a Borel condition. -/
theorem never_eq (hR : MeasurableSet R) (hS : IsCompact S) {W W' : X → E → Sph} (hm : ∀ u ∈ S, Measurable fun x => W x u)
    (hm' : ∀ u ∈ S, Measurable fun x => W' x u) (hc : ∀ x ∈ R, ContinuousOn (W x) S) (hc' : ∀ x ∈ R, ContinuousOn (W' x) S) :
    MeasurableSet {x | x ∈ R ∧ ∀ u ∈ S, W x u ≠ W' x u} := by
  have h := all_pos hR hS (φ := fun x u => dist (W x u) (W' x u)) (fun u hu => (hm u hu).dist (hm' u hu)) fun x hx u hu => (hc x hx u hu).dist (hc' x hx u hu)
  simpa only [dist_pos] using h

end

/-! ### The compact sets -/

/-- A part of the closed rectangle; all of them exhaust it. -/
def rows (n : ℕ) : Set ℂ := {z | |z.re| ≤ 4 - 1 / ((n : ℝ) + 1) ∧ z.im ∈ Icc 0 1}

/-- A part of the open rectangle. -/
def kern (n : ℕ) : Set ℂ := {z | |z.re| ≤ 4 - 1 / ((n : ℝ) + 1) ∧ z.im ∈ Icc (1 / ((n : ℝ) + 1)) (1 - 1 / ((n : ℝ) + 1))}

/-- A part of the two long sides. -/
def rail (n : ℕ) : Set ℂ := rows n ∩ {z | z.im = 0 ∨ z.im = 1}

theorem box_compact (a b c : ℝ) : IsCompact {z : ℂ | |z.re| ≤ a ∧ z.im ∈ Icc b c} := by
  have e : {z : ℂ | |z.re| ≤ a ∧ z.im ∈ Icc b c} = Icc (-a) a ×ℂ Icc b c := by
    ext z; simp only [mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le]
  rw [e]; exact isCompact_Icc.reProdIm isCompact_Icc

theorem rows_compact (n : ℕ) : IsCompact (rows n) := box_compact _ _ _
theorem kern_compact (n : ℕ) : IsCompact (kern n) := box_compact _ _ _
theorem rail_compact (n : ℕ) : IsCompact (rail n) := (rows_compact n).inter_right
  ((isClosed_eq Complex.continuous_im continuous_const).union (isClosed_eq Complex.continuous_im continuous_const))

theorem frac_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

theorem rows_sub (n : ℕ) : rows n ⊆ withRails := fun z hz => ⟨hz.1.trans_lt (by linarith [frac_pos n]), hz.2⟩
theorem kern_sub (n : ℕ) : kern n ⊆ rect := fun z hz =>
  ⟨hz.1.trans_lt (by linarith [frac_pos n]), (frac_pos n).trans_le hz.2.1, hz.2.2.trans_lt (by linarith [frac_pos n])⟩

theorem rows_mono {m n : ℕ} (h : m ≤ n) : rows m ⊆ rows n := fun z hz => ⟨hz.1.trans (by linarith [Nat.one_div_le_one_div (α := ℝ) h]), hz.2⟩

theorem rows_cover {z : ℂ} (hz : z ∈ withRails) : ∃ n, z ∈ rows n := by
  obtain ⟨n, h⟩ := exists_nat_one_div_lt (sub_pos.2 hz.1)
  exact ⟨n, by linarith, hz.2⟩

theorem kern_cover {z : ℂ} (hz : z ∈ rect) : ∃ n, z ∈ kern n := by
  obtain ⟨n, h⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hz.1) (lt_min hz.2.1 (sub_pos.2 hz.2.2)))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  exact ⟨n, by linarith, h2.le, by linarith⟩

theorem rail_iff {z : ℂ} : z ∈ withRails \ rect ↔ ∃ n, z ∈ rail n := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := rows_cover h1
    refine ⟨n, hn, ?_⟩
    by_contra k
    rw [mem_ofPred_eq, not_or] at k
    exact h2 ⟨h1.1, lt_of_le_of_ne h1.2.1 (Ne.symm k.1), lt_of_le_of_ne h1.2.2 k.2⟩
  · rintro ⟨n, h1, h2⟩
    refine ⟨rows_sub n h1, fun k => ?_⟩
    rcases h2 with h | h
    · exact k.2.1.ne' h
    · exact k.2.2.ne h

/-- A compact part of the half plane. -/
def core (n : ℕ) : Set Sph := {u | 1 / ((n : ℝ) + 1) ≤ infDist u halfᶜ}

theorem core_compact (n : ℕ) : IsCompact (core n) := (isClosed_le continuous_const (continuous_infDist_pt _)).isCompact

theorem compl_ne : (halfᶜ : Set Sph).Nonempty := ⟨pole, N15_1.pole_notMem_half⟩

theorem core_sub (n : ℕ) : core n ⊆ half := fun u hu => by
  by_contra h
  have h1 : 1 / ((n : ℝ) + 1) ≤ infDist u halfᶜ := hu
  rw [infDist_zero_of_mem h] at h1
  exact absurd h1 (not_le.2 (frac_pos n))

/-- The interior of `core n`, as an open set. -/
def core₀ (n : ℕ) : Set Sph := {u | 1 / ((n : ℝ) + 1) < infDist u halfᶜ}

theorem core₀_open (n : ℕ) : IsOpen (core₀ n) := isOpen_lt continuous_const (continuous_infDist_pt _)
theorem core₀_sub (n : ℕ) : core₀ n ⊆ core n := fun u h => (show 1 / ((n : ℝ) + 1) < infDist u halfᶜ from h).le
theorem core₀_mono {m n : ℕ} (h : m ≤ n) : core₀ m ⊆ core₀ n := fun _ hu => (Nat.one_div_le_one_div (α := ℝ) h).trans_lt hu

theorem core₀_cover {u : Sph} (hu : u ∈ half) : ∃ n, u ∈ core₀ n := by
  have h : 0 < infDist u halfᶜ := (isOpen_halfRegion.isClosed_compl.notMem_iff_infDist_pos compl_ne).1 (not_not.2 hu)
  exact exists_nat_one_div_lt h

end IGBlueprint.Lib.N11_4Tbo
