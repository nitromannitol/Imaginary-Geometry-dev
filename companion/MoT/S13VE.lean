import MoT.S13VD

/-!
# 13.V, part E: the beads are the components of `O_L ∪ O_R`: `Sk13.BeadsAreComps` from the matching alone

Text (`18-cyclic.tex` 222 to 234): "Inside a given open ambient interval a point of the chord can be at a contact with at most one exterior ray ... Thus it
belongs to at least one of the two open sets. At an ambient pinch it belongs to neither."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {s : Side} {i j : ℕ}

/-! ## Intervals of lengths -/

theorem isOpen_lenIoo (a l : ℝ≥0∞) : IsOpen (lenIoo a l) := isOpen_Ioo.preimage ENNReal.continuous_ofReal

theorem isPreconnected_lenIoo (a l : ℝ≥0∞) : IsPreconnected (lenIoo a l) :=
  (ordConnected_Ioo.preimage_mono fun _ _ h => ENNReal.ofReal_le_ofReal h).isPreconnected

theorem nonempty_lenIoo {a l : ℝ≥0∞} (ha : a < ⊤) (hl : 0 < l) : (lenIoo a l).Nonempty := by
  obtain ⟨y, h1, h2⟩ := exists_between (ENNReal.lt_add_right ha.ne hl.ne')
  exact ⟨y.toReal, by show a < _ ∧ _ < _; rw [ENNReal.ofReal_toReal (h2.trans_le le_top).ne]; exact ⟨h1, h2⟩⟩

theorem disjoint_lenIoo {a l a' l' : ℝ≥0∞} (h : a + l ≤ a') : Disjoint (lenIoo a l) (lenIoo a' l') :=
  disjoint_left.2 fun _ hx hx' => (hx.2.trans_le h).not_gt hx'.1

/-- The components of a union of disjoint open connected sets are these sets. -/
theorem components_iUnion {X ι : Type} [TopologicalSpace X] {I : ι → Set X} (ho : ∀ i, IsOpen (I i)) (hc : ∀ i, IsPreconnected (I i))
    (hn : ∀ i, (I i).Nonempty) (hd : Pairwise fun i j => Disjoint (I i) (I j)) : componentsOf (⋃ i, I i) = range I := by
  have key : ∀ i, ∀ x ∈ I i, connectedComponentIn (⋃ i, I i) x = I i := fun i x hx => by
    refine Subset.antisymm ?_ ((hc i).subset_connectedComponentIn hx (subset_iUnion I i))
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ j ∈ {j | j ≠ i}, I j) (ho i) (isOpen_biUnion fun j _ => ho j) ?_ ?_
      ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩), hx⟩ isPreconnected_connectedComponentIn
    · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  ext U
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (key i x hi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hn i
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, (key i x hx).symm⟩

/-! ## The intervals of the beads -/

variable (hS : Seamed γ r d)
include hS

theorem seamLen_eq (i : ℕ) : seamLen γ d i = beadTime γ (d .left) .left i univ := (beadTime_univ (hS.list .left) i).symm

theorem seamStart_eq (i : ℕ) : seamStart γ r d i = start γ r (d .left) .left i := by
  unfold seamStart start
  exact tsum_congr fun j => by rw [seamLen_eq hS]

theorem beadInterval_eq (i : ℕ) : beadInterval γ r d i = lenIoo (start γ r (d .left) .left i) (beadTime γ (d .left) .left i univ) := by
  unfold beadInterval; rw [seamLen_eq hS, seamStart_eq hS]

/-- A bead begins after the end of every bead before it. -/
theorem start_le (hi : (r i).isSome) (hij : lab r i < lab r j) :
    start γ r (d .left) .left i + beadTime γ (d .left) .left i univ ≤ start γ r (d .left) .left j := by
  unfold start
  rw [← tsum_ite_eq i (fun _ => beadTime γ (d .left) .left i univ), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_right fun h : _ ∧ _ => lt_irrefl _ h.2, ite_eq_left rfl, ite_eq_left ⟨hi, hij⟩, zero_add]
  · rw [ite_eq_right hk, add_zero]
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd ⟨h1.1, h1.2.trans hij⟩ h2, zero_le, le_rfl]

theorem disjoint_beads (hi : (r i).isSome) (hj : (r j).isSome) (hne : i ≠ j) : Disjoint (beadInterval γ r d i) (beadInterval γ r d j) := by
  rw [beadInterval_eq hS, beadInterval_eq hS]
  rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
  · exact disjoint_lenIoo (start_le hS hi h)
  · exact absurd (labelled hS i j hi hj h) hne
  · exact (disjoint_lenIoo (start_le hS hj h)).symm

theorem nonempty_bead (hi : (r i).isSome) : (beadInterval γ r d i).Nonempty := by
  rw [beadInterval_eq hS]; exact nonempty_lenIoo (start_fin hS hi .left) (total_pos hS hi)

theorem mem_bead (hi : (r i).isSome) {x : ℝ} : x ∈ beadInterval γ r d i ↔
    ∃ t ∈ Ioo (0 : ℝ) 1, start γ r (d .left) .left i + len (lenOf γ r d i) (crv r i) t = ENNReal.ofReal x := by
  rw [beadInterval_eq hS]
  have hA := arc hS hi
  have hf := (start_fin hS hi .left).ne
  constructor
  · exact fun h => exists_time hS hi h.1 h.2
  · rintro ⟨t, ht, e⟩
    have ht' := Ioo_subset_Icc_self ht
    have h1 := len_mono hA ⟨le_rfl, zero_le_one⟩ ht' ht.1
    have h2 := len_mono hA ht' ⟨zero_le_one, le_rfl⟩ ht.2
    rw [len_zero] at h1; rw [len_one hS hi .left] at h2
    show _ < ENNReal.ofReal x ∧ ENNReal.ofReal x < _
    rw [← e]
    exact ⟨ENNReal.lt_add_right hf h1.ne', ENNReal.add_lt_add_left hf h2⟩

/-- The interval of an output bead: the positions of the times of its piece. -/
theorem mem_piece (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) {x : ℝ} :
    x ∈ lenIoo (first γ (d s) s m) (bankTotal γ (fieldAt (d s).out m) s.opp) ↔ ∃ t ∈ Ioo (((d s).piece m).a s.opp) (((d s).piece m).b s.opp),
      start γ r (d .left) .left ((d s).idx m) + len (lenOf γ r d ((d s).idx m)) (crv r ((d s).idx m)) t = ENNReal.ofReal x := by
  obtain ⟨hi, hp⟩ := (hS.list s).piece m hm
  obtain ⟨h0, h1, h2⟩ := times hp s.opp
  have hA := arc hS hi
  have hf := (start_fin hS hi .left).ne
  have M := len_mono hA
  have ma : ((d s).piece m).a s.opp ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.le.trans h2⟩
  have mb : ((d s).piece m).b s.opp ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1.le, h2⟩
  have e1 : first γ (d s) s m = _ := (first_time (hS.list s) hm).trans (pos_len hS hi s ma.2)
  have e2 : first γ (d s) s m + _ = _ := (last_time (hS.list s) hm).trans (pos_len hS hi s mb.2)
  have e : x ∈ lenIoo (first γ (d s) s m) (bankTotal γ (fieldAt (d s).out m) s.opp) ↔
      ENNReal.ofReal x ∈ Ioo (first γ (d s) s m) (first γ (d s) s m + bankTotal γ (fieldAt (d s).out m) s.opp) := Iff.rfl
  rw [e, e2, e1]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : ENNReal.ofReal x < start γ r (d .left) .left ((d s).idx m) + beadTime γ (d .left) .left ((d s).idx m) univ := by
      rw [← len_one hS hi .left]; exact h4.trans_le (add_le_add_right (M.monotoneOn mb ⟨zero_le_one, le_rfl⟩ mb.2) _)
    obtain ⟨t, ht, et⟩ := exists_time hS hi (le_self_add.trans_lt h3) h5
    rw [← et] at h3 h4
    exact ⟨t, ⟨(M.lt_iff_lt ma (Ioo_subset_Icc_self ht)).1 ((ENNReal.add_lt_add_iff_left hf).1 h3),
      (M.lt_iff_lt (Ioo_subset_Icc_self ht) mb).1 ((ENNReal.add_lt_add_iff_left hf).1 h4)⟩, et⟩
  · rintro ⟨t, ht, et⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans ht.1.le, ht.2.le.trans h2⟩
    rw [← et]
    exact ⟨ENNReal.add_lt_add_left hf (M ma ht' ht.1), ENNReal.add_lt_add_left hf (M ht' mb ht.2)⟩

/-- An output interval lies in the interval of its bead. -/
theorem piece_sub (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) :
    lenIoo (first γ (d s) s m) (bankTotal γ (fieldAt (d s).out m) s.opp) ⊆ beadInterval γ r d ((d s).idx m) := fun x hx => by
  obtain ⟨hi, hp⟩ := (hS.list s).piece m hm
  obtain ⟨h0, h1, h2⟩ := times hp s.opp
  obtain ⟨t, ht, e⟩ := (mem_piece hS s hm).1 hx
  exact (mem_bead hS hi).2 ⟨t, ⟨h0.trans_lt ht.1, ht.2.trans_le h2⟩, e⟩

theorem union_eq : openSeam γ (d .left).out .left ∪ openSeam γ (d .right).out .right = ⋃ i : {i // (r i).isSome}, beadInterval γ r d i := by
  have hs : ∀ s, openSeam γ (d s).out s = ⋃ m ∈ {m | ((d s).out m).isSome}, lenIoo (first γ (d s) s m) (bankTotal γ (fieldAt (d s).out m) s.opp) :=
    fun _ => rfl
  apply Subset.antisymm
  · have h : ∀ s, openSeam γ (d s).out s ⊆ ⋃ i : {i // (r i).isSome}, beadInterval γ r d i := fun s => by
      rw [hs]
      exact iUnion₂_subset fun m hm => (piece_sub hS s hm).trans (subset_iUnion (fun i : {i // (r i).isSome} => beadInterval γ r d i)
        ⟨_, ((hS.list s).piece m hm).1⟩)
    exact union_subset (h .left) (h .right)
  · refine iUnion_subset fun ⟨i, hi⟩ x hx => ?_
    obtain ⟨t, ht, e⟩ := (mem_bead hS hi).1 hx
    have h : ∀ s, t ∈ Off s (crv r i) → x ∈ openSeam γ (d s).out s := fun s h => by
      obtain ⟨m, y, hm, rfl, hy, rfl⟩ := (hS.list s).at hi h
      rw [hs]
      exact mem_iUnion₂.2 ⟨m, hm, (mem_piece hS s hm).2 ⟨_, u_mem ((hS.list s).piece m hm).2 hy, e⟩⟩
    exact (off_or ((hS.list .left).good i hi).1 ht).imp (h .left) (h .right)

/-- **The ambient beads are the components of `O_L ∪ O_R`.** -/
theorem comps : Sk13.BeadsAreComps γ r d := by
  refine ⟨fun i j hi hj h => ?_, ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := nonempty_bead hS hi
    exact disjoint_left.1 (disjoint_beads hS hi hj hne) hx (h ▸ hx)
  · rw [union_eq hS, components_iUnion (I := fun i : {i // (r i).isSome} => beadInterval γ r d i)
      (fun i => isOpen_lenIoo _ _) (fun i => isPreconnected_lenIoo _ _) (fun i => nonempty_bead hS i.2)
      fun i j h => disjoint_beads hS i.2 j.2 fun h' => h (Subtype.ext h')]
    ext I
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩

end MoT.S13V
