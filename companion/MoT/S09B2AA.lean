import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.SrfChain

/-!
# Piece 9g1, part A: a countable ordered family from its lists (no field, no probability)

`L n` is the list, in order, of the members of size `> ε n`. An entry is named by its place `(n, k)`, coded by `Nat.pair n k`; it is *new* in
the list `n` if its size is not `> ε (n-1)`. To compare two entries one looks for both of them in a common longer list `M`: the entry `(n, k)` is the
entry `J` of the list `M` which has size `> ε n` and exactly `k` such entries before it (`Pos`). The label of an entry is the sum of
`2^{-q}` over the new entries `q` before it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

/-! ## The rules -/

/-- The cutoffs `1, 1/2, 1/3, …`. -/
def cutE (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))

theorem cutE_anti {n m : ℕ} (h : n ≤ m) : cutE m ≤ cutE n := by
  refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem exists_cutE {a : ℝ≥0∞} (h : 0 < a) : ∃ n, cutE n < a := by
  have h1 : Tendsto cutE atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  exact (h1.eventually_lt_const h).exists

section Rules

variable {X : Type} (s : X → ℝ≥0∞)

/-- The size of an entry, `0` if there is none. -/
def siz (o : Option X) : ℝ≥0∞ := o.elim 0 s

/-- The entry has size `> ε n`. -/
def Big (n : ℕ) (o : Option X) : Prop := cutE n < siz s o

/-- How many entries before `J` in the list `l` have size `> ε n`. -/
def cnt (l : ℕ → Option X) (n J : ℕ) : ℕ := ∑ j ∈ Finset.range J, if Big s n (l j) then 1 else 0

/-- The entry `(n, k)` is the entry `J` of the list `M`. -/
def Pos (L : ℕ → ℕ → Option X) (M n k J : ℕ) : Prop := Big s n (L M J) ∧ cnt s (L M) n J = k

/-- The entry `p` comes before the entry `q`. -/
def Rel (L : ℕ → ℕ → Option X) (p q : ℕ) : Prop :=
  ∃ M J J', p.unpair.1 ≤ M ∧ q.unpair.1 ≤ M ∧ J < J' ∧ Pos s L M p.unpair.1 p.unpair.2 J ∧ Pos s L M q.unpair.1 q.unpair.2 J'

/-- The entry `p` is new in its list. -/
def New (L : ℕ → ℕ → Option X) (p : ℕ) : Prop :=
  Big s p.unpair.1 (L p.unpair.1 p.unpair.2) ∧ ∀ n < p.unpair.1, ¬ Big s n (L p.unpair.1 p.unpair.2)

/-- The label. -/
def label (L : ℕ → ℕ → Option X) (p : ℕ) : ℝ := ∑' q, if New s L q ∧ Rel s L q p then (1 / 2 : ℝ) ^ q else 0

/-- The labelled collection of the new entries. -/
def raw (L : ℕ → ℕ → Option X) : RawChain X := fun p =>
  if New s L p then (L p.unpair.1 p.unpair.2).map fun x => (label s L p, x) else none

/-! ## The rules are Borel -/

variable [MeasurableSpace X] {s}

theorem measurable_siz (hs : Measurable s) : Measurable (siz s) := by
  intro B hB
  have e : siz s ⁻¹' B = (if (0 : ℝ≥0∞) ∈ B then {none} else ∅) ∪ some '' (s ⁻¹' B) := by
    ext o; cases o <;> by_cases h : (0 : ℝ≥0∞) ∈ B <;> simp [siz, h]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hs hB, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

/-- An entry with a second variable. -/
theorem measurable_pairing {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω] {o : Ω → Option X} {y : Ω → Y}
    (ho : Measurable o) (hy : Measurable y) : Measurable fun ω => (o ω).map fun x => (y ω, x) := by
  have e1 : ∀ A : Set X, MeasurableSet A → MeasurableSet (some '' A : Set (Option X)) := fun A hA =>
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
  have e0 : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · convert ho e0 using 1
    ext ω; simp
  · -- the good sets of pairs
    have key : ∀ A : Set (Y × X), MeasurableSet A → MeasurableSet ((fun ω => (o ω).map fun x => (y ω, x)) ⁻¹' (some '' A)) := by
      refine MeasurableSpace.induction_on_inter (C := fun A _ => MeasurableSet ((fun ω => (o ω).map fun x => (y ω, x)) ⁻¹' (some '' A)))
        generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
      · simp
      · rintro _ ⟨U, hU, V, hV, rfl⟩
        convert (hy hU).inter (ho (e1 V hV)) using 1
        ext ω
        cases h : o ω <;> simp [h]
      · intro A _ h
        have h1 : MeasurableSet (o ⁻¹' {none}ᶜ) := ho (MeasurableSet.compl e0)
        convert MeasurableSet.inter h1 (MeasurableSet.compl h) using 1
        ext ω
        cases h : o ω <;> simp [h]
      · intro f _ _ h
        convert MeasurableSet.iUnion h using 1
        ext ω
        cases h : o ω <;> simp [h]
    exact key A hA

variable (hs : Measurable s)
include hs

theorem meas_big (n M J : ℕ) : MeasurableSet {L : ℕ → ℕ → Option X | Big s n (L M J)} :=
  measurableSet_lt measurable_const ((measurable_siz hs).comp ((measurable_pi_apply J).comp (measurable_pi_apply M)))

theorem meas_pos (M n k J : ℕ) : MeasurableSet {L : ℕ → ℕ → Option X | Pos s L M n k J} := by
  have h : Measurable fun L : ℕ → ℕ → Option X => cnt s (L M) n J :=
    Finset.measurable_sum _ fun j _ => Measurable.ite (meas_big hs n M j) measurable_const measurable_const
  exact (meas_big hs n M J).inter (h (measurableSet_singleton k))

theorem meas_rel (p q : ℕ) : MeasurableSet {L : ℕ → ℕ → Option X | Rel s L p q} := by
  simp only [Rel, ofPred_exists]
  refine .iUnion fun M => .iUnion fun J => .iUnion fun J' => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((meas_pos hs _ _ _ _).inter (meas_pos hs _ _ _ _))))

theorem meas_new (p : ℕ) : MeasurableSet {L : ℕ → ℕ → Option X | New s L p} := by
  have h : MeasurableSet {L : ℕ → ℕ → Option X | ∀ n < p.unpair.1, ¬ Big s n (L p.unpair.1 p.unpair.2)} := by
    simp only [ofPred_forall]
    exact .iInter fun n => .iInter fun _ => (meas_big hs _ _ _).compl
  exact (meas_big hs _ _ _).inter h

theorem meas_label (p : ℕ) : Measurable fun L : ℕ → ℕ → Option X => label s L p :=
  Measurable.tsum fun q => Measurable.ite ((meas_new hs q).inter (meas_rel hs q p)) measurable_const measurable_const

theorem measurable_raw : Measurable (raw s) :=
  measurable_pi_iff.2 fun p => Measurable.ite (meas_new hs p)
    (measurable_pairing ((measurable_pi_apply _).comp (measurable_pi_apply _)) (meas_label hs p)) measurable_const

end Rules

/-! ## The rules find the family -/

section Family

variable {X ι : Type} {before : ι → ι → Prop} {A : ι → ℝ≥0∞}

/-- The members of size `> ε n` before `i`. -/
def upTo (before : ι → ι → Prop) (A : ι → ℝ≥0∞) (n : ℕ) (i : ι) : Set ι := {j | before j i ∧ cutE n < A j}

/-- `L` is the sequence of the lists of an ordered family with the objects `g` of the sizes `A`. -/
structure IsLists (s : X → ℝ≥0∞) (before : ι → ι → Prop) (A : ι → ℝ≥0∞) (g : ι → X) (L : ℕ → ℕ → Option X) : Prop where
  irrefl : ∀ i, ¬ before i i
  trans : ∀ i j k, before i j → before j k → before i k
  total : ∀ i j, before i j ∨ i = j ∨ before j i
  pos : ∀ i, 0 < A i
  size : ∀ i, s (g i) = A i
  finite : ∀ n i, (upTo before A n i).Finite
  found : ∀ n i, cutE n < A i → L n (upTo before A n i).ncard = some (g i)
  only : ∀ n J x, L n J = some x → ∃ i, cutE n < A i ∧ (upTo before A n i).ncard = J

variable {s : X → ℝ≥0∞} {g : ι → X} {L : ℕ → ℕ → Option X} (H : IsLists s before A g L)
include H

namespace IsLists

theorem big {M : ℕ} {i : ι} (hi : cutE M < A i) (n : ℕ) : Big s n (L M (upTo before A M i).ncard) ↔ cutE n < A i := by
  unfold Big; rw [H.found M i hi]
  show cutE n < s (g i) ↔ _
  rw [H.size]

theorem rk_lt {n : ℕ} {i j : ι} (hi : cutE n < A i) (h : before i j) : (upTo before A n i).ncard < (upTo before A n j).ncard :=
  ncard_lt_ncard ⟨fun _ hk => ⟨H.trans _ _ _ hk.1 h, hk.2⟩, fun hk => H.irrefl i (hk (show i ∈ upTo before A n j from ⟨h, hi⟩)).1⟩ (H.finite n j)

theorem rk_lt_iff {n : ℕ} {i j : ι} (hi : cutE n < A i) (hj : cutE n < A j) :
    (upTo before A n i).ncard < (upTo before A n j).ncard ↔ before i j := by
  refine ⟨fun h => ?_, H.rk_lt hi⟩
  rcases H.total i j with h1 | rfl | h1
  · exact h1
  · exact absurd h (lt_irrefl _)
  · exact absurd h (H.rk_lt hj h1).not_gt

theorem rk_inj {n : ℕ} {i j : ι} (hi : cutE n < A i) (hj : cutE n < A j) (h : (upTo before A n i).ncard = (upTo before A n j).ncard) : i = j := by
  rcases H.total i j with h1 | h1 | h1
  · exact absurd h (H.rk_lt hi h1).ne
  · exact h1
  · exact absurd h (H.rk_lt hj h1).ne'

theorem of_big {n M J : ℕ} (h : Big s n (L M J)) : ∃ i, cutE M < A i ∧ (upTo before A M i).ncard = J := by
  cases hx : L M J with
  | none => rw [hx] at h; exact absurd h (by simp [Big, siz])
  | some x => exact H.only M J x hx

theorem cnt_eq {n M : ℕ} (hnM : n ≤ M) {i : ι} (hi : cutE M < A i) :
    cnt s (L M) n (upTo before A M i).ncard = (upTo before A n i).ncard := by
  have h1 : cnt s (L M) n (upTo before A M i).ncard =
      (((Finset.range (upTo before A M i).ncard).filter fun j => Big s n (L M j) : Finset ℕ) : Set ℕ).ncard := by
    rw [ncard_coe_finset, Finset.card_filter]; rfl
  have hb : ∀ j ∈ upTo before A n i, cutE M < A j := fun j hj => (cutE_anti hnM).trans_lt hj.2
  have h2 : (fun j => (upTo before A M j).ncard) '' upTo before A n i =
      (((Finset.range (upTo before A M i).ncard).filter fun j => Big s n (L M j) : Finset ℕ) : Set ℕ) := by
    ext J
    simp only [mem_image, Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨H.rk_lt (hb j hj) hj.1, (H.big (hb j hj) n).2 hj.2⟩
    · rintro ⟨hJ, hJ'⟩
      obtain ⟨j, hj, rfl⟩ := H.of_big hJ'
      exact ⟨j, ⟨(H.rk_lt_iff hj hi).1 hJ, (H.big hj n).1 hJ'⟩, rfl⟩
  rw [h1, ← h2, InjOn.ncard_image fun j hj j' hj' e => H.rk_inj (hb j hj) (hb j' hj') e]

/-- The entry `(n, rank of i)` stands in the longer list `M` at the rank of `i` there, and only there. -/
theorem pos_iff {n M J : ℕ} (hnM : n ≤ M) {i : ι} (hi : cutE n < A i) :
    Pos s L M n (upTo before A n i).ncard J ↔ J = (upTo before A M i).ncard := by
  have hiM := (cutE_anti hnM).trans_lt hi
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := H.of_big h1
    rw [H.cnt_eq hnM hj] at h2
    rw [H.rk_inj ((H.big hj n).1 h1) hi h2]
  · rintro rfl
    exact ⟨(H.big hiM n).2 hi, H.cnt_eq hnM hiM⟩

/-- The first list in which `i` stands. -/
def lvl (H : IsLists s before A g L) (i : ι) : ℕ := Nat.find (exists_cutE (H.pos i))

theorem lvl_big (i : ι) : cutE (H.lvl i) < A i := Nat.find_spec (exists_cutE (H.pos i))

/-- The name of `i`: its place in the first list in which it stands. -/
def code (H : IsLists s before A g L) (i : ι) : ℕ := Nat.pair (H.lvl i) (upTo before A (H.lvl i) i).ncard

theorem new_iff (p : ℕ) : New s L p ↔ ∃ i, H.code i = p := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, e⟩ := H.of_big h1
    refine ⟨i, ?_⟩
    have h3 : H.lvl i = p.unpair.1 := by
      refine (Nat.find_eq_iff _).2 ⟨hi, fun n hn hc => h2 n hn ?_⟩
      rw [← e]; exact (H.big hi n).2 hc
    unfold code
    rw [h3, e, Nat.pair_unpair]
  · rintro ⟨i, rfl⟩
    unfold New code
    simp only [Nat.unpair_pair]
    exact ⟨(H.big (H.lvl_big i) _).2 (H.lvl_big i), fun n hn hc => Nat.find_min (exists_cutE (H.pos i)) hn ((H.big (H.lvl_big i) n).1 hc)⟩

theorem code_inj : Function.Injective H.code := fun i j h => by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  have hj := H.lvl_big j
  rw [← h1] at hj h2
  exact H.rk_inj (H.lvl_big i) hj h2

theorem rel_iff (i j : ι) : Rel s L (H.code i) (H.code j) ↔ before i j := by
  unfold Rel code
  simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨M, J, J', h1, h2, h3, h4, h5⟩
    rw [H.pos_iff h1 (H.lvl_big i)] at h4
    rw [H.pos_iff h2 (H.lvl_big j)] at h5
    subst h4 h5
    exact (H.rk_lt_iff ((cutE_anti h1).trans_lt (H.lvl_big i)) ((cutE_anti h2).trans_lt (H.lvl_big j))).1 h3
  · intro h
    have h1 := le_max_left (H.lvl i) (H.lvl j)
    have h2 := le_max_right (H.lvl i) (H.lvl j)
    exact ⟨_, _, _, h1, h2, H.rk_lt ((cutE_anti h1).trans_lt (H.lvl_big i)) h,
      (H.pos_iff h1 (H.lvl_big i)).2 rfl, (H.pos_iff h2 (H.lvl_big j)).2 rfl⟩

theorem label_lt {i j : ι} (h : before i j) : label s L (H.code i) < label s L (H.code j) := by
  have hsum : ∀ p, Summable fun q => if New s L q ∧ Rel s L q p then (1 / 2 : ℝ) ^ q else 0 := fun p =>
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity) (fun q => by split_ifs; exacts [le_rfl, by positivity])
      summable_geometric_two
  refine Summable.tsum_lt_tsum (i := H.code i) (fun q => ?_) ?_ (hsum _) (hsum _)
  · by_cases hq : New s L q ∧ Rel s L q (H.code i)
    · obtain ⟨k, rfl⟩ := (H.new_iff q).1 hq.1
      have : Rel s L (H.code k) (H.code j) := (H.rel_iff k j).2 (H.trans _ _ _ ((H.rel_iff k i).1 hq.2) h)
      rw [ite_eq_left hq, ite_eq_left ⟨hq.1, this⟩]
    · rw [ite_eq_right hq]; split_ifs <;> positivity
  · rw [ite_eq_right fun hq => H.irrefl i ((H.rel_iff i i).1 hq.2),
      ite_eq_left ⟨(H.new_iff _).2 ⟨i, rfl⟩, (H.rel_iff i j).2 h⟩]
    positivity

theorem label_lt_iff (i j : ι) : label s L (H.code i) < label s L (H.code j) ↔ before i j := by
  refine ⟨fun h => ?_, H.label_lt⟩
  rcases H.total i j with h1 | rfl | h1
  · exact h1
  · exact absurd h (lt_irrefl _)
  · exact absurd h (H.label_lt h1).not_gt

theorem raw_code (i : ι) : raw s L (H.code i) = some (label s L (H.code i), g i) := by
  unfold raw
  rw [ite_eq_left ((H.new_iff _).2 ⟨i, rfl⟩)]
  have : L (H.code i).unpair.1 (H.code i).unpair.2 = some (g i) := by
    unfold code; simp only [Nat.unpair_pair]; exact H.found _ i (H.lvl_big i)
  rw [this]; rfl

/-- **The new entries are the family**, each member once, in its order. -/
theorem raw_lists : ∃ e : {n // (raw s L n).isSome} ≃ ι, (∀ n : {n // (raw s L n).isSome}, ((raw s L n).get n.2).2 = g (e n)) ∧
    ∀ n m : {n // (raw s L n).isSome}, ((raw s L n).get n.2).1 < ((raw s L m).get m.2).1 ↔ before (e n) (e m) := by
  have hsome : ∀ i, (raw s L (H.code i)).isSome := fun i => by rw [H.raw_code]; rfl
  let φ : ι → {n // (raw s L n).isSome} := fun i => ⟨H.code i, hsome i⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j h => H.code_inj (congrArg Subtype.val h), fun ⟨n, hn⟩ => ?_⟩
    have h1 : New s L n := by
      by_contra h
      unfold raw at hn; rw [ite_eq_right h] at hn; exact absurd hn (by simp)
    obtain ⟨i, rfl⟩ := (H.new_iff n).1 h1
    exact ⟨i, rfl⟩
  have hget : ∀ i, (raw s L (φ i)).get (φ i).2 = (label s L (H.code i), g i) := fun i =>
    Option.get_of_eq_some _ (H.raw_code i)
  refine ⟨(Equiv.ofBijective φ hφ).symm, fun n => ?_, fun n m => ?_⟩
  · obtain ⟨i, rfl⟩ := hφ.2 n
    rw [hget, Equiv.ofBijective_symm_apply_apply]
  · obtain ⟨i, rfl⟩ := hφ.2 n
    obtain ⟨j, rfl⟩ := hφ.2 m
    rw [hget, hget, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]
    exact H.label_lt_iff i j

end IsLists

end Family

end MoT.S09B2A
