import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib
import MoT.S13C0Def

/-!
# 13.R1, part C: ordered chains in normal form

`T` gives a size to each object. The bead `i` of a labelled chain `s` lies on the line of sizes in the interval `(pre s i, pre s i + sz s i)`. If the labels
are different, the sizes positive and the prefixes finite (`Good`), these intervals are disjoint and ordered like the beads. `Ord T s` lists the beads again:
the bead whose interval contains the point `qq k` of a fixed dense sequence is the entry `k`, with the label `qq k` (only for the first such `k`).
* `same_ord`: `Ord T s` is the same ordered chain as `s`, if `s` is good. * `ord_congr`: for ANY two equal ordered chains `Ord` is the same.
* `measurable_ord`, `measurableSet_good`. * `ord_map`: `Ord` commutes with maps of the objects which keep the size.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S13R1

variable {X Y : Type} (T : X → ℝ≥0∞)

/-- The size of an entry; an empty one has size `0`. -/
def sz (s : RawChain X) (i : ℕ) : ℝ≥0∞ := (s i).elim 0 fun p => T p.2

/-- The sum of the sizes before the entry `i`. -/
def pre (s : RawChain X) (i : ℕ) : ℝ≥0∞ := ∑' j, if lab s j < lab s i then sz T s j else 0

/-- A dense sequence of points on the line of sizes. -/
def qq (k : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 k

/-- The point `qq k` lies in the interval of the entry `i`. -/
def Meets (s : RawChain X) (k i : ℕ) : Prop := pre T s i < qq k ∧ (qq k : ℝ≥0∞) < pre T s i + sz T s i

/-- `i` is the only such entry, and `k` the first such point for `i`. -/
def Hit (s : RawChain X) (k i : ℕ) : Prop := Meets T s k i ∧ (∀ i', Meets T s k i' → i' = i) ∧ ∀ k' < k, ¬ Meets T s k' i

def pick (s : RawChain X) (k : ℕ) : ℕ := if h : ∃ i, Hit T s k i then h.choose + 1 else 0

def entry (s : RawChain X) (k : ℕ) : ℕ → Option (ℝ × X)
  | 0 => none
  | i + 1 => (s i).map fun p => ((qq k : ℝ), p.2)

/-- **The normal form of the order.** -/
def Ord (s : RawChain X) : RawChain X := fun k => entry s k (pick T s k)

/-- Different labels, positive sizes, finite prefixes. -/
structure Good (s : RawChain X) : Prop where
  labels : S13C0.Labelled s
  pos : ∀ i, (s i).isSome → 0 < sz T s i
  fin : ∀ i, (s i).isSome → pre T s i < ⊤

variable {T} {r s : RawChain X} {k k' i i' : ℕ}

theorem lab_elim (s : RawChain X) (i : ℕ) : lab s i = (s i).elim 0 Prod.fst := by
  unfold lab; cases s i <;> rfl

theorem sz_none (h : ¬ (s i).isSome) : sz T s i = 0 := by
  unfold sz; rw [Option.not_isSome_iff_eq_none.1 h]; rfl

theorem Meets.isSome (h : Meets T s k i) : (s i).isSome := by
  by_contra h0
  have := h.1.trans h.2
  rw [sz_none h0, add_zero] at this
  exact lt_irrefl _ this

theorem Hit.eq (h : Hit T s k i) (h' : Hit T s k i') : i = i' := h'.2.1 _ h.1

theorem Hit.eq' (h : Hit T s k i) (h' : Hit T s k' i) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  exacts [absurd h.1 (h'.2.2 _ hk), hk, absurd h'.1 (h.2.2 _ hk)]

theorem pick_iff : pick T s k = i + 1 ↔ Hit T s k i := by
  unfold pick
  split_ifs with h
  · exact ⟨fun e => by rw [← Nat.succ_injective e]; exact h.choose_spec, fun h' => by rw [h.choose_spec.eq h']⟩
  · exact ⟨fun e => False.elim (by simpa using e), fun h' => absurd ⟨_, h'⟩ h⟩

theorem pick_zero (h : ¬ ∃ i, Hit T s k i) : pick T s k = 0 := dite_eq_right h

theorem ord_hit (h : Hit T s k i) : Ord T s k = (s i).map fun p => ((qq k : ℝ), p.2) := by
  unfold Ord; rw [pick_iff.2 h]; rfl

theorem ord_not (h : ¬ ∃ i, Hit T s k i) : Ord T s k = none := by
  unfold Ord; rw [pick_zero h]; rfl

theorem ord_isSome : (Ord T s k).isSome ↔ ∃ i, Hit T s k i := by
  constructor
  · intro h; by_contra h0; rw [ord_not h0] at h; exact absurd h (by simp)
  · rintro ⟨i, h⟩; rw [ord_hit h, Option.isSome_map]; exact h.1.isSome

/-! ## The normal form is the same chain -/

theorem sep (h : lab s i < lab s i') : pre T s i + sz T s i ≤ pre T s i' := by
  have e : pre T s i + sz T s i = ∑' j, ((if lab s j < lab s i then sz T s j else 0) + if j = i then sz T s i else 0) := by
    rw [ENNReal.tsum_add, tsum_ite_eq]; rfl
  rw [e]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [h]
  · by_cases hl : lab s j < lab s i
    · simp [hj, hl, hl.trans h]
    · simp [hj, hl]

theorem Good.lt_iff (H : Good T s) (h : Meets T s k i) (h' : Meets T s k' i') : i ≠ i' → (qq k < qq k' ↔ lab s i < lab s i') := by
  intro hne
  have key : ∀ {k k' i i' : ℕ}, Meets T s k i → Meets T s k' i' → lab s i < lab s i' → qq k < qq k' := fun h h' hl =>
    ENNReal.coe_lt_coe.1 (h.2.trans_le ((sep hl).trans h'.1.le))
  refine ⟨fun hq => ?_, key h h'⟩
  rcases lt_trichotomy (lab s i) (lab s i') with hl | hl | hl
  · exact hl
  · exact absurd (H.labels _ _ h.isSome h'.isSome hl) hne
  · exact absurd (key h' h hl) hq.not_gt

theorem Good.exists_hit (H : Good T s) (hi : (s i).isSome) : ∃ k, Hit T s k i := by
  have hU : IsOpen {r : ℝ≥0 | pre T s i < r ∧ (r : ℝ≥0∞) < pre T s i + sz T s i} :=
    (isOpen_lt continuous_const ENNReal.continuous_coe).inter (isOpen_lt ENNReal.continuous_coe continuous_const)
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.lt_add_right (H.fin i hi).ne (H.pos i hi).ne')
  have hex : ∃ k, Meets T s k i := by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hU ⟨r, h1, h2⟩
    exact ⟨k, hk⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i' h' => ?_, fun k' hk' => Nat.find_min hex hk'⟩
  by_contra hne
  have h3 := Nat.find_spec hex
  have h4 := (H.lt_iff h' h3 hne).not.1 (lt_irrefl _)
  have h5 := (H.lt_iff h3 h' (Ne.symm hne)).not.1 (lt_irrefl _)
  exact hne (H.labels _ _ h'.isSome hi (le_antisymm (not_lt.1 h5) (not_lt.1 h4)))

/-- **The normal form of a good chain is the same ordered chain.** -/
theorem same_ord (H : Good T s) : SameChain s (Ord T s) := by
  choose f hf using fun n : {n // (s n).isSome} => H.exists_hit n.2
  let g : {n // (s n).isSome} → {k // (Ord T s k).isSome} := fun n => ⟨f n, ord_isSome.2 ⟨_, hf n⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun n m e => Subtype.ext ?_, fun ⟨k, hk⟩ => ?_⟩
    · have e1 : f n = f m := congrArg Subtype.val e
      have := hf m; rw [← e1] at this
      exact (hf n).eq this
    · obtain ⟨i, hi⟩ := ord_isSome.1 hk
      exact ⟨⟨i, hi.1.isSome⟩, Subtype.ext ((hf ⟨i, hi.1.isSome⟩).eq' hi)⟩
  have hget : ∀ n : {n // (s n).isSome}, (Ord T s (g n)).get (g n).2 = ((qq (f n) : ℝ), ((s n).get n.2).2) := fun n => by
    have h1 := ord_hit (hf n)
    apply Option.some_injective
    rw [Option.some_get]
    refine h1.trans ?_
    conv_lhs => rw [← Option.some_get n.2]
    rfl
  refine ⟨Equiv.ofBijective g hg, fun n => ?_, fun n m => ?_⟩
  · show _ = ((Ord T s (g n)).get (g n).2).2
    rw [hget]
  · show _ ↔ ((Ord T s (g n)).get (g n).2).1 < ((Ord T s (g m)).get (g m).2).1
    rw [hget, hget]
    have hl : ∀ n : {n // (s n).isSome}, ((s n).get n.2).1 = lab s n := fun n => by
      rw [lab_elim]; conv_rhs => rw [← Option.some_get n.2]
      rfl
    rw [hl, hl]
    by_cases e : n = m
    · subst e; simp
    · rw [← H.lt_iff (hf n).1 (hf m).1 fun h => e (Subtype.ext h)]
      exact NNReal.coe_lt_coe.symm

/-! ## Two equal chains have the same normal form -/

theorem get_lab (n : {n // (s n).isSome}) : ((s n).get n.2).1 = lab s n := by
  rw [lab_elim]; conv_rhs => rw [← Option.some_get n.2]
  rfl

theorem get_sz (n : {n // (s n).isSome}) : T ((s n).get n.2).2 = sz T s n := by
  unfold sz; conv_rhs => rw [← Option.some_get n.2]
  rfl

section Congr

variable (e : {n // (r n).isSome} ≃ {n // (s n).isSome}) (h1 : ∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2)
  (h2 : ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔ ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1)
include h1 h2

theorem sz_congr (n : {n // (r n).isSome}) : sz T r n = sz T s (e n) := by rw [← get_sz, ← get_sz, h1]

theorem lab_congr (n m : {n // (r n).isSome}) : lab r n < lab r m ↔ lab s (e n) < lab s (e m) := by
  have := h2 n m
  rwa [get_lab, get_lab, get_lab, get_lab] at this

theorem pre_congr (n : {n // (r n).isSome}) : pre T r n = pre T s (e n) := by
  have key : ∀ (u : RawChain X) (i : ℕ), pre T u i = ∑' j : {n // (u n).isSome}, if lab u j < lab u i then sz T u j else 0 := fun u i => by
    refine (tsum_subtype_eq_of_support_subset (s := {n | (u n).isSome}) (f := fun j => if lab u j < lab u i then sz T u j else 0) fun j hj => ?_).symm
    by_contra h0
    exact hj (by simp only [sz_none (T := T) h0, ite_self])
  rw [key, key, ← e.tsum_eq]
  exact tsum_congr fun j => by simp only [sz_congr e h1 h2, lab_congr e h1 h2 j n]

theorem meets_congr (n : {n // (r n).isSome}) : Meets T r k n ↔ Meets T s k (e n) := by
  unfold Meets; rw [pre_congr e h1 h2, sz_congr e h1 h2]

theorem hit_congr (n : {n // (r n).isSome}) : Hit T r k n ↔ Hit T s k (e n) := by
  refine and_congr (meets_congr e h1 h2 n) (and_congr ⟨fun h i hi => ?_, fun h i hi => ?_⟩ (forall₂_congr fun k' _ => not_congr (meets_congr e h1 h2 n)))
  · obtain ⟨m, hm⟩ := e.surjective ⟨i, hi.isSome⟩
    have hi' : i = (e m).1 := by rw [hm]
    subst hi'
    rw [Subtype.ext (h _ ((meets_congr e h1 h2 m).2 hi))]
  · have := h _ ((meets_congr e h1 h2 ⟨i, hi.isSome⟩).1 hi)
    exact congrArg Subtype.val (e.injective (Subtype.ext this))

end Congr

theorem ord_congr (h : SameChain r s) : Ord T r = Ord T s := by
  obtain ⟨e, h1, h2⟩ := h
  funext k
  by_cases hk : ∃ i, Hit T r k i
  · obtain ⟨i, hi⟩ := hk
    have hi' := (hit_congr e h1 h2 ⟨i, hi.1.isSome⟩).1 hi
    rw [ord_hit hi, ord_hit hi']
    have h3 := h1 ⟨i, hi.1.isSome⟩
    conv_lhs => rw [← Option.some_get hi.1.isSome]
    conv_rhs => rw [← Option.some_get (e ⟨i, hi.1.isSome⟩).2]
    simp only [Option.map_some, h3]
  · rw [ord_not hk, ord_not]
    rintro ⟨i, hi⟩
    obtain ⟨m, hm⟩ := e.surjective ⟨i, hi.1.isSome⟩
    refine hk ⟨m, (hit_congr e h1 h2 m).2 ?_⟩
    rw [hm]; exact hi

theorem good_of_same (h : SameChain r s) (H : Good T r) : Good T s := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ i, (s i).isSome → ∃ n, (e n).1 = i := fun i hi => by
    obtain ⟨n, hn⟩ := e.surjective ⟨i, hi⟩; exact ⟨n, congrArg Subtype.val hn⟩
  refine ⟨fun i j hi hj hl => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨n, rfl⟩ := hs i hi
    obtain ⟨m, rfl⟩ := hs j hj
    have h3 := (lab_congr e h1 h2 n m).not.2 hl.not_lt
    have h4 := (lab_congr e h1 h2 m n).not.2 hl.not_gt
    rw [Subtype.ext (H.labels _ _ n.2 m.2 (le_antisymm (not_lt.1 h4) (not_lt.1 h3)))]
  · obtain ⟨n, rfl⟩ := hs i hi
    rw [← sz_congr e h1 h2]; exact H.pos _ n.2
  · obtain ⟨n, rfl⟩ := hs i hi
    rw [← pre_congr e h1 h2]; exact H.fin _ n.2

theorem good_congr (h : SameChain r s) : Good T r ↔ Good T s := ⟨good_of_same h, good_of_same h.symm⟩

/-! ## Maps of the objects which keep the size -/

section Map

variable {T' : Y → ℝ≥0∞} (g : X → Y) (hg : ∀ x, T' (g x) = T x)

theorem lab_map (s : RawChain X) (i : ℕ) : lab (s.map g) i = lab s i := by
  rw [lab_elim, lab_elim]; unfold RawChain.map; cases s i <;> rfl

include hg

theorem sz_map (s : RawChain X) (i : ℕ) : sz T' (s.map g) i = sz T s i := by
  unfold sz RawChain.map; cases s i
  · rfl
  · exact hg _

theorem hit_map (s : RawChain X) (k i : ℕ) : Hit T' (s.map g) k i ↔ Hit T s k i := by
  have h1 : ∀ i, pre T' (s.map g) i = pre T s i := fun i => by unfold pre; simp only [lab_map, sz_map g hg]
  unfold Hit Meets
  simp only [h1, sz_map g hg]

theorem ord_map (s : RawChain X) : Ord T' (s.map g) = (Ord T s).map g := by
  funext k
  by_cases hk : ∃ i, Hit T s k i
  · obtain ⟨i, hi⟩ := hk
    show _ = (Ord T s k).map _
    rw [ord_hit hi, ord_hit ((hit_map g hg s k i).2 hi)]
    unfold RawChain.map; cases s i <;> rfl
  · show _ = (Ord T s k).map _
    rw [ord_not hk, ord_not]
    · rfl
    · simpa only [hit_map g hg] using hk

theorem good_map (s : RawChain X) : Good T' (s.map g) ↔ Good T s := by
  have h0 : ∀ i, (s.map g i).isSome ↔ (s i).isSome := fun i => by unfold RawChain.map; simp
  have h1 : ∀ i, pre T' (s.map g) i = pre T s i := fun i => by unfold pre; simp only [lab_map, sz_map g hg]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨fun i j hi hj hl => a i j ((h0 i).2 hi) ((h0 j).2 hj) (by rwa [lab_map, lab_map]),
      fun i hi => by rw [← sz_map g hg]; exact b i ((h0 i).2 hi), fun i hi => by rw [← h1]; exact c i ((h0 i).2 hi)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun i j hi hj hl => a i j ((h0 i).1 hi) ((h0 j).1 hj) (by rwa [lab_map, lab_map] at hl),
      fun i hi => by rw [sz_map g hg]; exact b i ((h0 i).1 hi), fun i hi => by rw [h1]; exact c i ((h0 i).1 hi)⟩

end Map

/-! ## Measurability -/

section Meas

variable [MeasurableSpace X] [MeasurableSpace Y]

theorem mimp {Z : Type} [MeasurableSpace Z] {p q : Z → Prop} (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) :
    MeasurableSet {z | p z → q z} := by
  have e : {z | p z → q z} = {z | p z}ᶜ ∪ {z | q z} := by ext z; exact imp_iff_not_or
  rw [e]; exact hp.compl.union hq

theorem mall {Z : Type} [MeasurableSpace Z] {p : ℕ → Z → Prop} (hp : ∀ i, MeasurableSet {z | p i z}) : MeasurableSet {z | ∀ i, p i z} := by
  have e : {z | ∀ i, p i z} = ⋂ i, {z | p i z} := by ext z; exact mem_iInter.symm
  rw [e]; exact MeasurableSet.iInter hp

theorem measurable_elim {f : X → Y} (hf : Measurable f) (z : Y) : Measurable fun o : Option X => o.elim z f := by
  intro B hB
  have e : (fun o : Option X => o.elim z f) ⁻¹' B = (if z ∈ B then {none} else ∅) ∪ some '' (f ⁻¹' B) := by
    ext o; cases o <;> by_cases h : z ∈ B <;> simp [h]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

theorem measurableSet_isSome (i : ℕ) : MeasurableSet {s : RawChain X | (s i).isSome} := by
  have h : MeasurableSet ({none}ᶜ : Set (Option (ℝ × X))) := (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl
  have e : {s : RawChain X | (s i).isSome} = (fun s => s i) ⁻¹' {none}ᶜ := by ext s; exact Option.isSome_iff_ne_none
  rw [e]; exact measurable_pi_apply i h

theorem measurable_lab (i : ℕ) : Measurable fun s : RawChain X => lab s i := by
  simp only [lab_elim]
  exact (measurable_elim measurable_fst _).comp (measurable_pi_apply i)

variable (hT : Measurable T)
include hT

theorem measurable_sz (i : ℕ) : Measurable fun s : RawChain X => sz T s i :=
  (measurable_elim (hT.comp measurable_snd) _).comp (measurable_pi_apply i)

theorem measurable_pre (i : ℕ) : Measurable fun s : RawChain X => pre T s i :=
  Measurable.tsum fun j => Measurable.ite (measurableSet_lt (measurable_lab j) (measurable_lab i)) (measurable_sz hT j) measurable_const

theorem measurableSet_meets (k i : ℕ) : MeasurableSet {s : RawChain X | Meets T s k i} :=
  (measurableSet_lt (measurable_pre hT i) measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_pre hT i).add (measurable_sz hT i)))

theorem measurableSet_hit (k i : ℕ) : MeasurableSet {s : RawChain X | Hit T s k i} := by
  exact (measurableSet_meets hT k i).inter (MeasurableSet.inter (mall fun i' => mimp (measurableSet_meets hT k i') (MeasurableSet.const _))
    (mall fun k' => mimp (MeasurableSet.const _) (measurableSet_meets hT k' i).compl))

theorem measurable_pick (k : ℕ) : Measurable fun s : RawChain X => pick T s k := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have e : (fun s : RawChain X => pick T s k) ⁻¹' {0} = (⋃ i, {s | Hit T s k i})ᶜ := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h ⟨i, hi⟩ => by rw [pick_iff.2 hi] at h; exact Nat.succ_ne_zero _ h, pick_zero⟩
    rw [e]; exact (MeasurableSet.iUnion fun i => measurableSet_hit hT k i).compl
  | succ i =>
    have e : (fun s : RawChain X => pick T s k) ⁻¹' {i + 1} = {s | Hit T s k i} := by ext s; exact pick_iff
    rw [e]; exact measurableSet_hit hT k i

theorem measurable_ord : Measurable (Ord T : RawChain X → RawChain X) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h1 : Measurable fun q : RawChain X × ℕ => entry q.1 k q.2 := by
    refine measurable_from_prod_countable_left fun n => ?_
    cases n with
    | zero => exact measurable_const
    | succ i => exact (measurable_option_map (measurable_const.prodMk measurable_snd)).comp (measurable_pi_apply i)
  exact h1.comp (measurable_id.prodMk (measurable_pick hT k))

theorem measurableSet_good : MeasurableSet {s : RawChain X | Good T s} := by
  have e : {s : RawChain X | Good T s} = {s | ∀ i j, (s i).isSome → (s j).isSome → lab s i = lab s j → i = j} ∩
      ({s | ∀ i, (s i).isSome → 0 < sz T s i} ∩ {s | ∀ i, (s i).isSome → pre T s i < ⊤}) := by
    ext s; exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine MeasurableSet.inter (mall fun i => mall fun j => mimp (measurableSet_isSome i) (mimp (measurableSet_isSome j) (mimp ?_ (MeasurableSet.const _))))
    (MeasurableSet.inter (mall fun i => mimp (measurableSet_isSome i) (measurableSet_lt measurable_const (measurable_sz hT i)))
      (mall fun i => mimp (measurableSet_isSome i) (measurableSet_lt (measurable_pre hT i) measurable_const)))
  exact measurableSet_eq_fun (measurable_lab i) (measurable_lab j)

end Meas

end MoT.S13R1
