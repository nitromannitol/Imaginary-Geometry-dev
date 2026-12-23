import IGBlueprint.Lib.N30_3FinSplit
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 30.3: plates for finitely many disjoint compact sets

`plateRich : PlateRich` and `plateTopo : PlateTopo`. Both use `exists_bump`: a test function which is
one near a compact set and zero near a disjoint closed set, and `glue`: sums of such functions with
integer weights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB

variable {U : Window}

/-- One near `K` and zero near `L`. -/
theorem exists_bump {K L : Set ℂ} (hK : IsCompact K) (hL : IsClosed L) (hKU : K ⊆ points U)
    (hKL : Disjoint K L) : ∃ u : zsSub (U : Set ℂ), (∀ x ∈ K, ∀ᶠ y in 𝓝 x, u.1 y = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, u.1 y = 0 := by
  let W : Window := ⟨points U \ L, U.isOpen.sdiff hL⟩
  have hKW : K ⊆ points W := fun x hx => ⟨hKU hx, disjoint_left.1 hKL hx⟩
  obtain ⟨g, h1, h2, h3, V, hV, hKV, h4⟩ := N26_1Fin.exists_plateau (U := W) hK hKW
  refine ⟨⟨g, h1, h2, h3.trans sdiff_subset⟩, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hV.mem_nhds (hKV hx)] with y hy using h4 hy
  · have h5 : x ∉ tsupport g := fun h => (h3 h).2 hx
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds h5] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

/-- Near a point where exactly one of the functions is one and the others are zero. -/
theorem glue (s : Finset ℤ) (u : ℤ → zsSub (U : Set ℂ)) {x : ℂ} {k : ℤ} (hk : k ∈ s)
    (h : ∀ j ∈ s, ∀ᶠ y in 𝓝 x, (u j).1 y = if j = k then 1 else 0) :
    ∀ᶠ y in 𝓝 x, (∑ j ∈ s, j • u j : zsSub (U : Set ℂ)).1 y = k := by
  filter_upwards [(Filter.eventually_all_finset s).2 h] with y hy
  have h1 : (∑ j ∈ s, j • u j : zsSub (U : Set ℂ)).1 y = ∑ j ∈ s, (j : ℝ) * (u j).1 y := by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zsmul_eq_mul]; rfl
  rw [h1, Finset.sum_congr rfl fun j hj => by rw [hy j hj]]
  simp [hk]

/-! ### Plates and components -/

/-- Values near the points of the sets. -/
theorem plateValues_of {m : ℕ} {E : Plates m} {a : Charges m} (v : zsSub (U : Set ℂ))
    (h : ∀ i, ∀ x ∈ E i, ∀ᶠ y in 𝓝 x, v.1 y = a i) : plateValues U E a v.1 :=
  ⟨v.2.1, v.2.2.1, v.2.2.2, fun i => ⟨{x | ∀ᶠ y in 𝓝 x, v.1 y = a i}, isOpen_setOfPred_eventually_nhds,
    h i, fun x hy => (show ∀ᶠ y in 𝓝 x, v.1 y = a i from hy).self_of_nhds⟩⟩

theorem plateTopo : PlateTopo := by
  intro m U E c S hS hE
  have hcpt : ∀ i, IsCompact (E i) := fun i => by
    by_cases h : S i
    · exact (hS i h).1
    · rw [hE i h]; exact isCompact_empty
  have hsub : ∀ i, E i ⊆ points U := fun i => by
    by_cases h : S i
    · exact (hS i h).2.2.2
    · rw [hE i h]; exact empty_subset _
  have hSi : ∀ i, ∀ x ∈ E i, S i := fun i x hx => by
    by_contra h
    rw [hE i h] at hx; exact hx
  refine ⟨fun a => ⟨?_, fun h => ?_⟩, fun v a hv hva => plateValues_of v fun i x hx => ?_⟩
  · rintro ⟨g, -, -, -, hg⟩ i j hi hj hij
    choose V hV hEV hgV using hg
    have hcj : c j ∈ ⋃ l, E l := mem_iUnion.2 ⟨j, (hS j hj).2.2.1⟩
    have h1 : g (c i) = g (c j) := by
      refine (isPreconnected_connectedComponentIn (x := c j) (F := ⋃ l, E l)).induction₂
        (fun x y => g x = g y) (fun x hx => ?_) (fun _ _ _ _ _ _ => Eq.trans)
        (fun _ _ _ _ => Eq.symm) hij (mem_connectedComponentIn hcj)
      obtain ⟨l, hl⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hV l).mem_nhds (hEV l hl))] with y hy
      exact (hgV l (hEV l hl)).trans (hgV l hy).symm
    have h2 : (a i : ℝ) = a j :=
      (hgV i (hEV i (hS i hi).2.2.1)).symm.trans (h1.trans (hgV j (hEV j (hS j hj).2.2.1)))
    exact_mod_cast h2
  · have hdis : ∀ i j x, x ∈ E i → x ∈ E j → a i = a j := fun i j x hi hj => by
      have h1 := hS i (hSi i x hi)
      have h2 := hS j (hSi j x hj)
      refine h i j (hSi i x hi) (hSi j x hj) ?_
      exact (h1.2.1.union ⟨x, hi, hj⟩ h2.2.1).isPreconnected.subset_connectedComponentIn
        (Or.inr h2.2.2.1) (union_subset (subset_iUnion _ i) (subset_iUnion _ j)) (Or.inl h1.2.2.1)
    have hb : ∀ b : ℤ, ∃ u : zsSub (U : Set ℂ),
        (∀ x ∈ ⋃ i, ⋃ (_ : a i = b), E i, ∀ᶠ y in 𝓝 x, u.1 y = 1) ∧
          ∀ x ∈ ⋃ i, ⋃ (_ : a i ≠ b), E i, ∀ᶠ y in 𝓝 x, u.1 y = 0 := fun b => by
      refine exists_bump (isCompact_iUnion fun i => isCompact_iUnion fun _ => hcpt i)
        (isCompact_iUnion fun i => isCompact_iUnion fun _ => hcpt i).isClosed
        (iUnion_subset fun i => iUnion_subset fun _ => hsub i) (disjoint_left.2 fun x hx hx' => ?_)
      simp only [mem_iUnion, exists_prop] at hx hx'
      obtain ⟨i, hi, hxi⟩ := hx
      obtain ⟨j, hj, hxj⟩ := hx'
      exact hj ((hdis i j x hxi hxj).symm.trans hi)
    choose u hu1 hu0 using hb
    refine ⟨_, plateValues_of (∑ b ∈ Finset.univ.image a, b • u b) fun i x hx =>
      glue _ u (Finset.mem_image_of_mem a (Finset.mem_univ i)) fun b _ => ?_⟩
    split_ifs with hbi
    · exact hu1 b x (mem_iUnion₂.2 ⟨i, hbi.symm, hx⟩)
    · exact hu0 b x (mem_iUnion₂.2 ⟨i, fun h => hbi h.symm, hx⟩)
  · have hi := hSi i x hx
    have h1 : v.1 x = v.1 (c i) := by
      refine (hS i hi).2.1.isPreconnected.induction₂ (fun x y => v.1 x = v.1 y) (fun y hy => ?_)
        (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx (hS i hi).2.2.1
      obtain ⟨j, hj⟩ := hv (mem_iUnion.2 ⟨i, hy⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hj] with w hw
      exact hj.self_of_nhds.trans hw.symm
    obtain ⟨j, hj⟩ := hv (mem_iUnion.2 ⟨i, hx⟩)
    filter_upwards [hj] with y hy
    rw [hy, ← hva i hi, ← h1, hj.self_of_nhds]

/-! ### Countably many plates -/

/-- The functions which are constant integers near finitely many points. -/
def flatSub {n : ℕ} (U : Window) (z : Fin n → ℂ) : AddSubgroup (zsSub (U : Set ℂ)) where
  carrier := {v | ∀ l, z l ∈ Flat v.1}
  zero_mem' := fun _ => ⟨0, Eventually.of_forall fun _ => Int.cast_zero.symm⟩
  add_mem' := fun {v w} hv hw l => by
    obtain ⟨j, hj⟩ := hv l
    obtain ⟨k, hk⟩ := hw l
    refine ⟨j + k, ?_⟩
    filter_upwards [hj, hk] with y h1 h2
    rw [Int.cast_add, ← h1, ← h2]; rfl
  neg_mem' := fun {v} hv l => by
    obtain ⟨j, hj⟩ := hv l
    refine ⟨-j, ?_⟩
    filter_upwards [hj] with y h1
    rw [Int.cast_neg, ← h1]; rfl

/-- A countable basis, as a type. -/
abbrev Bs : Type := TopologicalSpace.countableBasis ℂ

/-- Finite unions of basic sets. -/
def fu (p : Finset Bs) : Set ℂ := ⋃ A ∈ p, A.1

theorem isOpen_fu (p : Finset Bs) : IsOpen (fu p) :=
  isOpen_biUnion fun A _ => TopologicalSpace.isOpen_of_mem_countableBasis A.2

theorem exists_fu {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ p : Finset Bs, K ⊆ fu p ∧ fu p ⊆ O := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun A : {A : Bs // A.1 ⊆ O} => A.1.1)
    (fun A => TopologicalSpace.isOpen_of_mem_countableBasis A.1.2) fun x hx => by
      obtain ⟨A, hA, hxA, hAO⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (hKO hx) hO
      exact mem_iUnion.2 ⟨⟨⟨A, hA⟩, hAO⟩, hxA⟩
  refine ⟨t.image Subtype.val, fun x hx => ?_, iUnion₂_subset fun A hA => ?_⟩
  · obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨A.1, Finset.mem_image_of_mem _ hA, hxA⟩
  · obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA
    exact B.2

/-- One on the first union and zero on the second. -/
def Sep {n : ℕ} (z : Fin n → ℂ) (p : Finset Bs × Finset Bs) (u : zsSub (U : Set ℂ)) : Prop :=
  u ∈ flatSub U z ∧ (∀ x ∈ fu p.1, u.1 x = 1) ∧ ∀ x ∈ fu p.2, u.1 x = 0

/-- The chosen functions. -/
def sepF {n : ℕ} (U : Window) (z : Fin n → ℂ) (p : Finset Bs × Finset Bs) : zsSub (U : Set ℂ) :=
  if h : ∃ u : zsSub (U : Set ℂ), Sep z p u then h.choose else 0

theorem sepF_flat {n : ℕ} (z : Fin n → ℂ) (p : Finset Bs × Finset Bs) :
    sepF U z p ∈ flatSub U z := by
  unfold sepF
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

theorem exists_sepF {n : ℕ} (z : Fin n → ℂ) {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ points U) (hKL : Disjoint K L) : ∃ p, (∀ x ∈ K, ∀ᶠ y in 𝓝 x, (sepF U z p).1 y = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, (sepF U z p).1 y = 0 := by
  have hZ : (range z \ K).Finite := (finite_range z).subset sdiff_subset
  obtain ⟨u, h1, h0⟩ := exists_bump (U := U) hK (hL.isClosed.union hZ.isClosed) hKU
    (disjoint_union_right.2 ⟨hKL, disjoint_sdiff_right⟩)
  obtain ⟨p, hp, hpO⟩ := exists_fu hK (isOpen_setOfPred_eventually_nhds (p := fun y => u.1 y = 1)) h1
  obtain ⟨q, hq, hqO⟩ := exists_fu hL (isOpen_setOfPred_eventually_nhds (p := fun y => u.1 y = 0))
    fun x hx => h0 x (Or.inl hx)
  have hex : ∃ u : zsSub (U : Set ℂ), Sep z (p, q) u := by
    refine ⟨u, fun l => ?_, fun x hx => (hpO hx).self_of_nhds, fun x hx => (hqO hx).self_of_nhds⟩
    by_cases hl : z l ∈ K
    · exact ⟨1, by simpa using h1 _ hl⟩
    · exact ⟨0, by simpa using h0 _ (Or.inr ⟨mem_range_self l, hl⟩)⟩
  have hs : Sep z (p, q) (sepF U z (p, q)) := by
    unfold sepF; rw [dite_eq_left hex]; exact hex.choose_spec
  refine ⟨(p, q), fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [(isOpen_fu p).mem_nhds (hp hx)] with y hy using hs.2.1 y hy
  · filter_upwards [(isOpen_fu q).mem_nhds (hq hx)] with y hy using hs.2.2 y hy

theorem plateRich : PlateRich := by
  intro n U z _
  set 𝒮 := Submodule.span ℤ (range (sepF U z))
  refine ⟨𝒮.toAddSubgroup, ?_, fun v hv => ?_, fun K v hK hKU hKv => ?_⟩
  · have h1 : (𝒮 : Set (zsSub (U : Set ℂ))) =
        range (Finsupp.linearCombination ℤ (sepF U z)) := by
      rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
    show (𝒮 : Set (zsSub (U : Set ℂ))).Countable
    rw [h1]; exact countable_range _
  · have h1 : 𝒮 ≤ AddSubgroup.toIntSubmodule (flatSub U z) :=
      Submodule.span_le.2 (range_subset_iff.2 fun p => sepF_flat z p)
    exact h1 hv
  · set T : ℤ → Set ℂ := fun j => {x | ∀ᶠ y in 𝓝 x, v.1 y = j}
    have hT : ∀ j, IsOpen (T j) := fun j => isOpen_setOfPred_eventually_nhds
    have hTT : ∀ {i j x}, x ∈ T i → x ∈ T j → i = j := fun {i j x} hi hj => by
      have h1 : v.1 x = i := (show ∀ᶠ y in 𝓝 x, v.1 y = i from hi).self_of_nhds
      have h2 : v.1 x = j := (show ∀ᶠ y in 𝓝 x, v.1 y = j from hj).self_of_nhds
      exact_mod_cast h1.symm.trans h2
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover T hT fun x hx => mem_iUnion.2 (hKv hx)
    have hj : ∀ j, ∃ p, (∀ x ∈ K \ ⋃ i, ⋃ (_ : i ≠ j), T i, ∀ᶠ y in 𝓝 x, (sepF U z p).1 y = 1) ∧
        ∀ x ∈ K \ T j, ∀ᶠ y in 𝓝 x, (sepF U z p).1 y = 0 := fun j => by
      refine exists_sepF z (hK.diff (isOpen_iUnion fun i => isOpen_iUnion fun _ => hT i))
        (hK.diff (hT j)) (sdiff_subset.trans hKU) (disjoint_left.2 fun x hx hx' => ?_)
      obtain ⟨i, hi⟩ := hKv hx.1
      exact hx.2 (mem_iUnion₂.2 ⟨i, fun h => hx'.2 (h ▸ hi), hi⟩)
    choose p hp1 hp0 using hj
    refine ⟨∑ j ∈ s, j • sepF U z (p j), ?_, fun x hx => ?_⟩
    · exact 𝒮.sum_mem fun j _ => 𝒮.smul_mem j (Submodule.subset_span (mem_range_self _))
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hs hx)
      have h3 := glue s (fun j => sepF U z (p j)) (x := x) hk fun j _ => by
        split_ifs with hjk
        · refine hp1 j x ⟨hx, fun h => ?_⟩
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
          exact hi ((hTT hxi hxk).trans hjk.symm)
        · exact hp0 j x ⟨hx, fun h => hjk (hTT h hxk)⟩
      filter_upwards [hxk, h3] with y h1 h2 using h2.trans h1.symm

end IGBlueprint.Lib.N30_3Fin
