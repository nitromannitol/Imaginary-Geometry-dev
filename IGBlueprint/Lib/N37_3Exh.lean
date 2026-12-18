import IGBlueprint.Lib.N37_3Glue

/-!
# Node 37.3: the glued graph along an exhaustion

An exhaustion of `ℍ ∪ I` is a sequence of valid nests with outer flats in `I` whose inner caps
dominate (`Cap.within`) every valid cap with flat in `I` (`Exhaust`). Along it:

* `hits_edge_before`: a path from `0` in `closure half` that ends outside the closed
  cap `B` meets the edge of `B` before.
* `exists_cutoffsEx`: cut-offs `w j` equal to `v − u₀` on the closed middle caps of the first `j + 1`
  nests.
* `ae_trace_glueG`, `ae_edge_glueG`: almost surely under the law of mean `v`, the glued cap graph
  `glueG` has the trace clause, and on every nest with outer flat in `I` its edge is the opening
  graph of the restricted field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl

/-! ### Crossing the edge of a dominated cap -/

theorem edge_subset_closure {B : Cap} (hB : B.valid) :
    B.edge.trace ⊆ closure (onSphere B.inside) := fun p hp => by
  have : p ∈ frontier (onSphere B.inside) := by
    rw [N37_3.frontier_of_valid hB]; exact Or.inl hp
  exact frontier_subset_closure this

/-- **A path leaving the closed cap meets its edge first.** -/
theorem hits_edge_before {B : Cap} (hB : B.valid) {η : ℝ≥0 → ℂ} (hc : Continuous η)
    (h0 : η 0 = 0) {τ : ℝ≥0} (him : ∀ t ≤ τ, 0 ≤ (η t).im)
    (hout : pt (η τ) ∉ closure (onSphere B.inside)) :
    ∃ t < τ, pt (η t) ∈ B.edge.trace := by
  by_contra hno
  push Not at hno
  have hτE : pt (η τ) ∉ B.edge.trace := fun h => hout (edge_subset_closure hB h)
  set S := (fun t => pt (η t)) '' Icc 0 τ with hS
  have hpc : IsPreconnected S :=
    isPreconnected_Icc.image _ ((OnePoint.continuous_coe (X := ℂ)).comp hc).continuousOn
  have hSh : S ⊆ closure half := by
    rintro _ ⟨t, ht, rfl⟩
    exact N37_3.pt_mem_closure_half (him t ht.2)
  have hSE : ∀ y ∈ S, y ∉ B.edge.trace := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with hlt | heq
    · exact hno t hlt
    · rw [heq]; exact hτE
  have h0S : pt 0 ∈ S := ⟨0, ⟨le_rfl, bot_le⟩, by simp [h0]⟩
  exact hout (subset_closure_inside hB hpc hSh hSE h0S ⟨τ, ⟨bot_le, le_rfl⟩, rfl⟩)

/-- The points of a valid cap lie in the upper half `H`. -/
theorem points_subset_H {A : Cap} (hA : A.valid) : points A.inside ⊆ QuantumZipper.H := by
  intro z hz
  obtain ⟨z₀, -, hU⟩ := hA.2.2.2.2.2.1
  have h1 : pt z ∈ onSphere A.inside := ⟨z, hz, rfl⟩
  rw [hU] at h1
  obtain ⟨w, hw, hwz⟩ := (connectedComponentIn_subset _ _ h1).1
  rw [← OnePoint.coe_injective hwz]
  exact hw

theorem points_mono {A B : Cap} (h : onSphere A.inside ⊆ onSphere B.inside) :
    points A.inside ⊆ points B.inside := fun z hz => by
  obtain ⟨w, hw, hwz⟩ := h ⟨z, hz, rfl⟩
  rw [← OnePoint.coe_injective hwz]
  exact hw

/-! ### Exhaustions -/

/-- An exhaustion of `ℍ ∪ I` by valid nests. -/
structure Exhaust (I : Set ℝ) where
  N : ℕ → Nest
  valid : ∀ j, (N j).valid
  flat : ∀ j, (N j).outer.flat ⊆ I
  dom : ∀ B : Cap, B.valid → B.flat ⊆ I → ∃ j, B.within (N j).inner

/-- The closed middle caps of the first `j + 1` nests. -/
def Exhaust.K {I : Set ℝ} (E : Exhaust I) (j : ℕ) : Set ℂ :=
  ⋃ i ∈ Finset.range (j + 1), closure (points (E.N i).middle.inside)

theorem Exhaust.isCompact_K {I : Set ℝ} (E : Exhaust I) (j : ℕ) : IsCompact (E.K j) :=
  (Finset.range (j + 1)).isCompact_biUnion fun i _ =>
    N37_3.isCompact_closure_points (E.valid i).2.1

theorem Exhaust.K_subset {I : Set ℝ} (E : Exhaust I) (j : ℕ) : E.K j ⊆ N37_3.realDom I := by
  intro z hz him
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hz
  have hz' : ((z.re : ℝ) : ℂ) ∈ closure (points (E.N i).middle.inside) := by
    have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [him])
    rw [this]; exact hi
  exact E.flat i (N37_3.flat_of_contact (E.valid i) hz')

theorem Exhaust.mem_K {I : Set ℝ} (E : Exhaust I) {i j : ℕ} (hij : i ≤ j) {z : ℂ}
    (hz : z ∈ points (E.N i).middle.inside) : z ∈ E.K j :=
  mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hij), subset_closure hz⟩

/-- **Cut-offs along an exhaustion.** -/
theorem exists_cutoffsEx {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) (E : Exhaust d.I) :
    ∃ w : ℕ → ℂ → ℝ, (∀ j, Cutoff (w j)) ∧
      ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z := by
  have h := fun j => N37_3.exists_cut_valid hd (E.isCompact_K j) (E.K_subset j)
  choose w hw1 hw2 hw3 hw4 using h
  exact ⟨w, fun j => ⟨hw1 j, hw2 j, hw3 j⟩, hw4⟩

/-! ### The glued cap graph -/

/-- The cap graphs along an exhaustion. -/
def capG {d : RootData} {v : ℂ → ℝ} (G : HField → Stage) (w : ℕ → ℂ → ℝ) (h : HField) (j : ℕ) :
    Stage :=
  G (capShift d v (w j) h)

/-- The glued cap graph. -/
def glueG (d : RootData) (v : ℂ → ℝ) (G : HField → Stage) (w : ℕ → ℂ → ℝ) {I : Set ℝ}
    (E : Exhaust I) (h : HField) : Stage :=
  glueSt (capG (d := d) (v := v) G w h) fun j => exit (capG (d := d) (v := v) G w h j) (E.N j).inner

section

variable {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
  (hc : ∀ g, AllCont (G g)) (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
  (hloc : ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
    ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.edge (G h) N.inner = f (restrictField N.middle.inside h))
  (E : Exhaust d.I) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
  (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
include hd hc htr hloc hw hwK

theorem heq_of_cutoffs (j m : ℕ) (hjm : j ≤ m) (z : ℂ)
    (hz : z ∈ points (E.N j).middle.inside) : w j z = w m z := by
  have hH := points_subset_H (E.valid j).2.1 hz
  rw [hwK j z (E.mem_K le_rfl hz) hH, hwK m z (E.mem_K hjm hz) hH]

theorem ae_goodEx :
    ∀ᵐ h ∂gffLaw hWin v,
      Consistent (capG (d := d) (v := v) G w h)
        (fun j => exit (capG (d := d) (v := v) G w h j) (E.N j).inner) ∧
      (∀ j, d.trace (capG (d := d) (v := v) G w h j)) ∧
      ∀ j, ((exit (capG (d := d) (v := v) G w h j) (E.N j).inner : ℝ≥0) : ℝ≥0∞) <
        (capG (d := d) (v := v) G w h j).life :=
  ae_consistent hd hc htr hloc hw E.valid E.flat
    (heq_of_cutoffs hd hc htr hloc E hw hwK)

/-- A cap graph reaches the edge of a cap dominated by its inner cap before its exit. -/
theorem hits_of_within {h : HField} {j : ℕ}
    (htrj : d.trace (capG (d := d) (v := v) G w h j))
    (hlj : ((exit (capG (d := d) (v := v) G w h j) (E.N j).inner : ℝ≥0) : ℝ≥0∞) <
      (capG (d := d) (v := v) G w h j).life)
    {B : Cap} (hB : B.valid)
    (hdisj : Disjoint (closure (onSphere B.inside)) (E.N j).inner.edge.trace) :
    ∃ t < exit (capG (d := d) (v := v) G w h j) (E.N j).inner,
      pt ((capG (d := d) (v := v) G w h j).η t) ∈ B.edge.trace := by
  set b := capG (d := d) (v := v) G w h j
  have hin := (E.valid j).1
  have hInI : (E.N j).inner.flat ⊆ d.I := inner_flat_subset (E.valid j) (E.flat j)
  obtain ⟨-, hmem, -⟩ := exit_spec htrj (hc _).2 hin hInI
  refine hits_edge_before hB (hc _).2 htrj.2.1 (fun t ht => ?_)
    (fun h' => Set.disjoint_left.1 hdisj h' hmem)
  have hreg := (htrj.2.2.2.2.1 t (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hlj)).2.2
  rcases hreg with hH | ⟨x, -, hx⟩
  · exact (show (0 : ℝ) < (b.η t).im from hH).le
  · have hx' : (capG (d := d) (v := v) G w h j).η t = (x : ℂ) := hx.symm
    show 0 ≤ ((capG (d := d) (v := v) G w h j).η t).im
    rw [hx']; simp

/-- **The glued cap graph has the trace clause** almost surely. -/
theorem ae_trace_glueG : ∀ᵐ h ∂gffLaw hWin v, d.trace (glueG d v G w E h) := by
  filter_upwards [ae_goodEx hd hc htr hloc E hw hwK] with h ⟨hcon, htrj, hlj⟩
  have hcross : ∀ B : Cap, B.valid → B.flat ⊆ d.I → ∃ j, ∃ t < exit (capG (d := d) (v := v) G w h j)
      (E.N j).inner, pt ((capG (d := d) (v := v) G w h j).η t) ∈ B.edge.trace := by
    intro B hB hBI
    obtain ⟨j, hj⟩ := E.dom B hB hBI
    exact ⟨j, hits_of_within hd hc htr hloc E hw hwK (htrj j) (hlj j) hB hj.2.2.2⟩
  have hpos : ∃ j, 0 < exit (capG (d := d) (v := v) G w h j) (E.N j).inner := by
    obtain ⟨j, t, ht, -⟩ := hcross _ (E.valid 0).1 (inner_flat_subset (E.valid 0) (E.flat 0))
    exact ⟨j, lt_of_le_of_lt bot_le ht⟩
  exact trace_glue hcon htrj hlj hpos hcross

/-- **The edge clause of the glued cap graph.** -/
theorem ae_edge_glueG {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ d.I) :
    ∃ f, atOpening N d.k d.word f ∧
      ∀ᵐ h ∂gffLaw hWin v, d.edge (glueG d v G w E h) N.inner =
        f (restrictField N.middle.inside h) := by
  obtain ⟨f, hf, hfe⟩ := hloc N hN hNI
  obtain ⟨j, hj⟩ := E.dom N.outer hN.2.2.1 hNI
  refine ⟨f, hf, ?_⟩
  have hsub : points N.middle.inside ⊆ points (E.N j).middle.inside :=
    points_mono ((hN.2.2.2.2.2.2.1.trans hj.2.2.1).trans (E.valid j).2.2.2.1.2.2.1)
  have hV := N37_3.inside_le_hWin hN.2.1
  have hres : ∀ h : HField, restrictField N.middle.inside (capShift d v (w j) h) =
      restrictField N.middle.inside h := fun h => by
    have e := restrict_sub_regular_eq hV (locInt_corr hd (hw j)) locallyIntegrableOn_zero
      (fun z hz => by
        have hz' := hsub hz
        have hH := points_subset_H (E.valid j).2.1 hz'
        simp only [Pi.sub_apply, hwK j z (E.mem_K le_rfl hz') hH, sub_self]) h
    rw [N25_2.regular_zero, sub_zero] at e
    exact e
  have hclo : closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) :=
    closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1)
  filter_upwards [ae_goodEx hd hc htr hloc E hw hwK, ae_capShift hd (hw j) hfe]
    with h ⟨hcon, htrj, hlj⟩ he
  obtain ⟨t, ht, hmem⟩ := hits_of_within hd hc htr hloc E hw hwK (htrj j) (hlj j) hN.1
    (Set.disjoint_of_subset_left hclo hj.2.2.2)
  have hcj : Continuous (capG (d := d) (v := v) G w h j).η := (hc _).2
  rw [glueG, edge_glue hcon hcj ht hmem]
  show d.edge (G (capShift d v (w j) h)) N.inner = _
  rw [he, hres]

end

end IGBlueprint.Lib.N37_3Ed
