import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S04J0

/-!
# Pieces 9d2 and 9e, part D: the list of an ordered family is a Borel function of its chain

No field in it. `X` are the objects with a size `T : X → [0,∞]` and a reading `N : X → Y`. `nthB T N ε before mark n` is the reading of the member of
size `> ε` with exactly `n` earlier members of size `> ε`: `nthBig` of `Sk09Def` is a case of it. `chainList` is the same for a chain, and Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

variable {X Y ι κ : Type}

/-- A strict total order. -/
structure Ord (before : ι → ι → Prop) : Prop where
  irrefl : ∀ i, ¬ before i i
  trans : ∀ i j k, before i j → before j k → before i k
  total : ∀ i j, before i j ∨ i = j ∨ before j i

/-- `i` is large and has exactly `n` large members before it. -/
def Big (T : ι → ℝ≥0∞) (before : ι → ι → Prop) (ε : ℝ) (n : ℕ) (i : ι) : Prop :=
  ENNReal.ofReal ε < T i ∧ {j | before j i ∧ ENNReal.ofReal ε < T j}.Finite ∧ {j | before j i ∧ ENNReal.ofReal ε < T j}.ncard = n

theorem Big.unique {T : ι → ℝ≥0∞} {before : ι → ι → Prop} {ε : ℝ} {n : ℕ} (O : Ord before) {i j : ι} (hi : Big T before ε n i)
    (hj : Big T before ε n j) : i = j := by
  have key : ∀ k l, Big T before ε n k → Big T before ε n l → ¬ before k l := by
    intro k l hk hl hkl
    have hlt : {m | before m k ∧ ENNReal.ofReal ε < T m}.ncard < {m | before m l ∧ ENNReal.ofReal ε < T m}.ncard := by
      refine ncard_lt_ncard ⟨fun m hm => ⟨O.trans _ _ _ hm.1 hkl, hm.2⟩, fun h => ?_⟩ hl.2.1
      exact O.irrefl k (h (show k ∈ {m | before m l ∧ ENNReal.ofReal ε < T m} from ⟨hkl, hk.1⟩)).1
    exact hlt.ne (hk.2.2.trans hl.2.2.symm)
  rcases O.total i j with h | h | h
  · exact absurd h (key _ _ hi hj)
  · exact h
  · exact absurd h (key _ _ hj hi)

/-- The list of an ordered family. -/
def nthB (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) (before : ι → ι → Prop) (mark : ι → X) (n : ℕ) : Option Y :=
  if H : ∃ i, Big (T ∘ mark) before ε n i then some (N (mark H.choose)) else none

theorem nthB_some {T : X → ℝ≥0∞} {N : X → Y} {ε : ℝ} {before : ι → ι → Prop} {mark : ι → X} {n : ℕ} (O : Ord before) {i : ι}
    (hi : Big (T ∘ mark) before ε n i) : nthB T N ε before mark n = some (N (mark i)) := by
  have H : ∃ i, Big (T ∘ mark) before ε n i := ⟨i, hi⟩
  unfold nthB
  rw [dite_eq_left H, Big.unique O H.choose_spec hi]

theorem nthB_none {T : X → ℝ≥0∞} {N : X → Y} {ε : ℝ} {before : ι → ι → Prop} {mark : ι → X} {n : ℕ}
    (h : ∀ i, ¬ Big (T ∘ mark) before ε n i) : nthB T N ε before mark n = none := by
  unfold nthB
  exact dite_eq_right fun ⟨i, hi⟩ => h i hi

/-- **Small members do not count**: a family and a part of it which contains all large members have the same list. The sizes and the readings of
the two families may be different functions, if they agree on the members. -/
theorem nthB_part {X' : Type} {T : X → ℝ≥0∞} {N : X → Y} {T' : X' → ℝ≥0∞} {N' : X' → Y} {ε : ℝ} {before : ι → ι → Prop} {mark : ι → X}
    {before' : κ → κ → Prop} {mark' : κ → X'} (O : Ord before) (φ : κ → ι) (hφ : Function.Injective φ)
    (hb : ∀ k l, before' k l ↔ before (φ k) (φ l)) (hT : ∀ k, T' (mark' k) = T (mark (φ k))) (hN : ∀ k, N' (mark' k) = N (mark (φ k)))
    (hbig : ∀ i, ENNReal.ofReal ε < T (mark i) → i ∈ range φ) :
    nthB T' N' ε before' mark' = nthB T N ε before mark := by
  have O' : Ord before' := by
    refine ⟨fun k h => O.irrefl _ ((hb _ _).1 h), fun i j k h h' => (hb _ _).2 (O.trans _ _ _ ((hb _ _).1 h) ((hb _ _).1 h')), fun k l => ?_⟩
    rcases O.total (φ k) (φ l) with h | h | h
    · exact Or.inl ((hb _ _).2 h)
    · exact Or.inr (Or.inl (hφ h))
    · exact Or.inr (Or.inr ((hb _ _).2 h))
  have hB : ∀ n k, Big (T' ∘ mark') before' ε n k ↔ Big (T ∘ mark) before ε n (φ k) := by
    intro n k
    have e : {j | before j (φ k) ∧ ENNReal.ofReal ε < (T ∘ mark) j} = φ '' {j | before' j k ∧ ENNReal.ofReal ε < (T' ∘ mark') j} := by
      ext j
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨l, rfl⟩ := hbig j h2
        exact ⟨l, ⟨(hb _ _).2 h1, by show _ < T' (mark' l); rw [hT]; exact h2⟩, rfl⟩
      · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hb _ _).1 h1, by show _ < T (mark (φ l)); rw [← hT]; exact h2⟩
    unfold Big
    rw [e, ncard_image_of_injective _ hφ, finite_image_iff hφ.injOn]
    simp only [Function.comp, hT]
  funext n
  by_cases H : ∃ i, Big (T ∘ mark) before ε n i
  · obtain ⟨i, hi⟩ := H
    obtain ⟨k, rfl⟩ := hbig i hi.1
    rw [nthB_some O hi, nthB_some O' ((hB n k).2 hi), hN]
  · push Not at H
    rw [nthB_none H, nthB_none fun k hk => H _ ((hB n k).1 hk)]

/-! ## The list of a chain -/

/-- The occupied entries, their order and their objects. -/
abbrev Ent (R : RawChain X) : Type := {n // (R n).isSome}
def Ent.before {R : RawChain X} (i j : Ent R) : Prop := ((R i.1).get i.2).1 < ((R j.1).get j.2).1
def Ent.obj {R : RawChain X} (i : Ent R) : X := ((R i.1).get i.2).2

/-- Different entries have different labels. -/
def Distinct (R : RawChain X) : Prop := ∀ i j : Ent R, ((R i.1).get i.2).1 = ((R j.1).get j.2).1 → i = j

theorem ord_of_distinct {R : RawChain X} (h : Distinct R) : Ord (Ent.before (R := R)) := by
  refine ⟨fun i => lt_irrefl _, fun i j k => lt_trans, fun i j => ?_⟩
  rcases lt_trichotomy ((R i.1).get i.2).1 ((R j.1).get j.2).1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (h i j h1))
  · exact Or.inr (Or.inr h1)

/-- `R` lists the family. -/
def ListsOf (before : ι → ι → Prop) (mark : ι → X) (R : RawChain X) : Prop :=
  ∃ e : Ent R ≃ ι, (∀ n, Ent.obj n = mark (e n)) ∧ ∀ n m : Ent R, n.before m ↔ before (e n) (e m)

theorem distinct_of_lists {before : ι → ι → Prop} {mark : ι → X} {R : RawChain X} (O : Ord before) (h : ListsOf before mark R) : Distinct R := by
  obtain ⟨e, -, h2⟩ := h
  intro i j hij
  rcases O.total (e i) (e j) with h | h | h
  · exact absurd ((h2 _ _).2 h) (by unfold Ent.before; rw [hij]; exact lt_irrefl _)
  · exact e.injective h
  · exact absurd ((h2 _ _).2 h) (by unfold Ent.before; rw [hij]; exact lt_irrefl _)

/-- The list of a labelled collection; empty if two labels agree. -/
def rawList (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) (R : RawChain X) : ℕ → Option Y :=
  if Distinct R then nthB T N ε (Ent.before (R := R)) Ent.obj else fun _ => none

theorem rawList_eq (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) {before : ι → ι → Prop} {mark : ι → X} {R : RawChain X} (O : Ord before)
    (h : ListsOf before mark R) : rawList T N ε R = nthB T N ε before mark := by
  unfold rawList
  rw [ite_eq_left (distinct_of_lists O h)]
  obtain ⟨e, h1, h2⟩ := h
  exact nthB_part O e e.injective h2 (fun k => by rw [h1]) (fun k => by rw [h1]) fun i _ => e.surjective i

theorem rawList_same (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) {R S : RawChain X} (h : SameChain R S) : rawList T N ε R = rawList T N ε S := by
  have key : ∀ {R S : RawChain X}, SameChain R S → ListsOf (Ent.before (R := S)) Ent.obj R := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩
  by_cases hS : Distinct S
  · rw [rawList_eq T N ε (ord_of_distinct hS) (key h)]
    unfold rawList; rw [ite_eq_left hS]
  · have hR : ¬ Distinct R := fun hR => hS (distinct_of_lists (ord_of_distinct hR) (key h.symm))
    unfold rawList; rw [ite_eq_right hS, ite_eq_right hR]

/-- **The list of a chain.** -/
def chainList (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) : Chain X → ℕ → Option Y :=
  Quotient.lift (rawList T N ε) fun _ _ h => rawList_same T N ε h

theorem chainList_mk (T : X → ℝ≥0∞) (N : X → Y) (ε : ℝ) (R : RawChain X) : chainList T N ε (Chain.mk R) = rawList T N ε R := rfl

/-! ## It is Borel -/

section Meas

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The label and the size of an entry; `0` if there is none. -/
def labO (o : Option (ℝ × X)) : ℝ := o.elim 0 Prod.fst
def sizeO (T : X → ℝ≥0∞) (o : Option (ℝ × X)) : ℝ≥0∞ := o.elim 0 fun p => T p.2

omit [MeasurableSpace X] in
theorem labO_eq {R : RawChain X} (i : Ent R) : labO (R i.1) = ((R i.1).get i.2).1 := by
  obtain ⟨n, hn⟩ := i
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
  simp [labO, hx]

omit [MeasurableSpace X] in
theorem sizeO_eq (T : X → ℝ≥0∞) {R : RawChain X} (i : Ent R) : sizeO T (R i.1) = T i.obj := by
  obtain ⟨n, hn⟩ := i
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
  simp [sizeO, Ent.obj, hx]

omit [MeasurableSpace X] in
theorem some_of_size {T : X → ℝ≥0∞} {ε : ℝ} {o : Option (ℝ × X)} (h : ENNReal.ofReal ε < sizeO T o) : o.isSome := by
  cases o with
  | none => exact absurd h not_lt_zero
  | some x => rfl

/-- `Big`, read from the entries with their numbers. -/
def BigN (T : X → ℝ≥0∞) (ε : ℝ) (n i : ℕ) (R : RawChain X) : Prop :=
  ENNReal.ofReal ε < sizeO T (R i) ∧ {j : ℕ | labO (R j) < labO (R i) ∧ ENNReal.ofReal ε < sizeO T (R j)}.encard = n

theorem bigN_iff (T : X → ℝ≥0∞) (ε : ℝ) (n : ℕ) {R : RawChain X} (i : Ent R) :
    BigN T ε n i.1 R ↔ Big (T ∘ Ent.obj) Ent.before ε n i := by
  have e : {j : ℕ | labO (R j) < labO (R i.1) ∧ ENNReal.ofReal ε < sizeO T (R j)} =
      Subtype.val '' {j : Ent R | j.before i ∧ ENNReal.ofReal ε < (T ∘ Ent.obj) j} := by
    ext j
    constructor
    · rintro ⟨h1, h2⟩
      let k : Ent R := ⟨j, some_of_size h2⟩
      exact ⟨k, ⟨by unfold Ent.before; rw [← labO_eq k, ← labO_eq i]; exact h1, by show _ < T k.obj; rw [← sizeO_eq T k]; exact h2⟩, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rw [labO_eq, labO_eq]; exact h1, by rw [sizeO_eq]; exact h2⟩
  unfold BigN Big
  rw [e, Subtype.val_injective.encard_image, sizeO_eq]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [← h1.cast_ncard_eq, h2]⟩
  have hf := finite_of_encard_eq_coe h
  exact ⟨hf, by have := hf.cast_ncard_eq; rw [h] at this; exact_mod_cast this⟩

theorem measurable_labO : Measurable (labO (X := X)) := S04J0.measurable_elim 0 measurable_fst
theorem measurable_sizeO {T : X → ℝ≥0∞} (hT : Measurable T) : Measurable (sizeO T) := S04J0.measurable_elim 0 (hT.comp measurable_snd)

theorem measurableSet_bigN {T : X → ℝ≥0∞} (hT : Measurable T) (ε : ℝ) (n i : ℕ) : MeasurableSet {R : RawChain X | BigN T ε n i R} := by
  have hl : ∀ j, Measurable fun R : RawChain X => labO (R j) := fun j => measurable_labO.comp (measurable_pi_apply j)
  have hs : ∀ j, Measurable fun R : RawChain X => sizeO T (R j) := fun j => (measurable_sizeO hT).comp (measurable_pi_apply j)
  refine (measurableSet_lt measurable_const (hs i)).inter ?_
  have h1 : Measurable fun R : RawChain X => {j : ℕ | labO (R j) < labO (R i) ∧ ENNReal.ofReal ε < sizeO T (R j)} :=
    measurable_set_iff.2 fun j => measurableSet_setOf.1 ((measurableSet_lt (hl j) (hl i)).inter (measurableSet_lt measurable_const (hs j)))
  exact (measurable_encard.comp h1) (measurableSet_singleton _)

theorem measurableSet_isSome (i : ℕ) : MeasurableSet {R : RawChain X | (R i).isSome} := by
  have h : MeasurableSet ({none}ᶜ : Set (Option (ℝ × X))) := (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl
  convert (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × X)) i) h using 1
  ext R; simp [Option.isSome_iff_ne_none]

theorem measurableSet_distinct : MeasurableSet {R : RawChain X | Distinct R} := by
  have e : {R : RawChain X | Distinct R} = ⋂ i : ℕ, ⋂ j : ℕ, {R | (R i).isSome ∧ (R j).isSome ∧ labO (R i) = labO (R j) → i = j} := by
    ext R
    simp only [mem_iInter]
    refine ⟨fun h i j ⟨h1, h2, h3⟩ => congrArg Subtype.val (h ⟨i, h1⟩ ⟨j, h2⟩ ?_), fun h i j hij => Subtype.ext (h i j ⟨i.2, j.2, ?_⟩)⟩
    · rw [← labO_eq, ← labO_eq]; exact h3
    · rw [labO_eq, labO_eq]; exact hij
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hl : ∀ j, Measurable fun R : RawChain X => labO (R j) := fun j => measurable_labO.comp (measurable_pi_apply j)
  by_cases hij : i = j
  · convert MeasurableSet.univ; simp [hij]
  · convert ((measurableSet_isSome i).inter ((measurableSet_isSome j).inter (measurableSet_eq_fun (hl i) (hl j)))).compl using 1
    ext R
    simp only [hij, imp_false]; rfl

theorem measurable_rawList {T : X → ℝ≥0∞} {N : X → Y} (hT : Measurable T) (hN : Measurable N) (ε : ℝ) : Measurable (rawList T N ε) := by
  refine measurable_pi_iff.2 fun n B hB => ?_
  let N' : Option (ℝ × X) → Option Y := Option.map fun p => N p.2
  have hN' : Measurable N' := measurable_option_map (hN.comp measurable_snd)
  have e : (fun R : RawChain X => rawList T N ε R n) ⁻¹' B =
      ({R | Distinct R}ᶜ ∩ {_R | none ∈ B}) ∪ ({R | Distinct R} ∩ ((⋃ i : ℕ, {R | BigN T ε n i R} ∩ (fun R => N' (R i)) ⁻¹' B) ∪
        ((⋂ i : ℕ, {R | BigN T ε n i R}ᶜ) ∩ {_R | none ∈ B}))) := by
    ext R
    by_cases hD : Distinct R
    · have h1 : rawList T N ε R n = nthB T N ε (Ent.before (R := R)) Ent.obj n := by unfold rawList; rw [ite_eq_left hD]
      have hval : ∀ i : Ent R, N' (R i.1) = some (N i.obj) := fun i => by
        obtain ⟨m, hm⟩ := i
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
        simp [N', Ent.obj, hx]
      by_cases H : ∃ i : Ent R, Big (T ∘ Ent.obj) Ent.before ε n i
      · obtain ⟨i, hi⟩ := H
        have h2 := (nthB_some (N := N) (ord_of_distinct hD) hi)
        have h3 : ∀ j : ℕ, BigN T ε n j R → j = i.1 := fun j hj =>
          congrArg Subtype.val (Big.unique (ord_of_distinct hD) ((bigN_iff T ε n ⟨j, some_of_size hj.1⟩).1 hj) hi)
        have h4 := (bigN_iff T ε n i).2 hi
        simp only [mem_preimage, h1, h2, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_iInter]
        constructor
        · exact fun h => Or.inr ⟨hD, Or.inl ⟨i.1, h4, by rw [hval]; exact h⟩⟩
        · rintro (⟨h, -⟩ | ⟨-, ⟨j, hj, h⟩ | ⟨h, -⟩⟩)
          · exact absurd hD h
          · rw [h3 j hj, hval] at h; exact h
          · exact absurd h4 (h i.1)
      · push Not at H
        have h2 := nthB_none (N := N) H
        have h3 : ∀ j : ℕ, ¬ BigN T ε n j R := fun j hj => H ⟨j, some_of_size hj.1⟩ ((bigN_iff T ε n ⟨j, some_of_size hj.1⟩).1 hj)
        simp only [mem_preimage, h1, h2, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_iInter]
        constructor
        · exact fun h => Or.inr ⟨hD, Or.inr ⟨h3, h⟩⟩
        · rintro (⟨h, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, h⟩⟩)
          · exact absurd hD h
          · exact absurd hj (h3 j)
          · exact h
    · have h1 : rawList T N ε R n = none := by unfold rawList; rw [ite_eq_right hD]
      simp only [mem_preimage, h1, mem_union, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h => Or.inl ⟨hD, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd h.1 hD⟩
  rw [e]
  refine (measurableSet_distinct.compl.inter (MeasurableSet.const _)).union (measurableSet_distinct.inter (.union (.iUnion fun i => ?_) (.inter (.iInter fun i => ?_) (.const _))))
  · exact (measurableSet_bigN hT ε n i).inter ((hN'.comp (measurable_pi_apply i)) hB)
  · exact (measurableSet_bigN hT ε n i).compl

theorem measurable_chainList {T : X → ℝ≥0∞} {N : X → Y} (hT : Measurable T) (hN : Measurable N) (ε : ℝ) : Measurable (chainList T N ε) :=
  fun _ hB => measurable_rawList hT hN ε hB

/-! ## Properties of all members, and change of the members -/

/-- All members have the property `p`. -/
def chainAll (p : X → Prop) : Chain X → Prop :=
  Quotient.lift (fun R : RawChain X => ∀ i : Ent R, p i.obj) fun _ _ ⟨e, h1, _⟩ => propext
    ⟨fun h i => by have := h (e.symm i); rwa [show Ent.obj (e.symm i) = Ent.obj (e (e.symm i)) from h1 _, e.apply_symm_apply] at this,
      fun h i => by have := h (e i); rwa [show Ent.obj (e i) = Ent.obj i from (h1 _).symm] at this⟩

theorem measurableSet_chainAll {p : X → Prop} (hp : MeasurableSet {x | p x}) : MeasurableSet {C : Chain X | chainAll p C} := by
  show MeasurableSet {R : RawChain X | ∀ i : Ent R, p i.obj}
  have hq : Measurable fun o : Option (ℝ × X) => o.elim (1 : ℝ≥0∞) ({x | p x}.indicator 1 ∘ Prod.snd) :=
    S04J0.measurable_elim 1 ((measurable_one.indicator hp).comp measurable_snd)
  have e : {R : RawChain X | ∀ i : Ent R, p i.obj} = ⋂ i : ℕ, {R | (R i).elim (1 : ℝ≥0∞) ({x | p x}.indicator 1 ∘ Prod.snd) = 1} := by
    ext R
    simp only [mem_iInter]
    have key : ∀ i : Ent R, (R i.1).elim (1 : ℝ≥0∞) ({x | p x}.indicator 1 ∘ Prod.snd) = 1 ↔ p i.obj := fun i => by
      obtain ⟨m, hm⟩ := i
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
      by_cases h : p x.2 <;> simp [Ent.obj, hx, h, indicator]
    refine ⟨fun h i => ?_, fun h i => (key i).1 (h i.1)⟩
    by_cases hi : (R i).isSome
    · exact (key ⟨i, hi⟩).2 (h ⟨i, hi⟩)
    · rw [Option.not_isSome_iff_eq_none] at hi
      show (R i).elim _ _ = _
      rw [hi]; rfl
  rw [e]
  exact .iInter fun i => (hq.comp (measurable_pi_apply i)) (measurableSet_singleton 1)

end Meas

theorem chainAll_mk (p : X → Prop) (R : RawChain X) : chainAll p (Chain.mk R) ↔ ∀ i : Ent R, p i.obj := Iff.rfl

end MoT.S09D2
