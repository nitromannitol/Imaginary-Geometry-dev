import IGBlueprint.Lib.N46_2FinTes
import IGBlueprint.Lib.N46_2FinMeaF

/-!
# Node 46.2: reading the visits from the tested pairs

`Rdr`: the three tests of the hypothesis `tested`. All data of the visits are functions of the countable family `y` of tested pairs
(label, section, lift): the event `ev`, the chosen lift `ch`, the successful pair `su`, the domain `dom`, the prior labels `pr`.
`Con y v`: the relations between them, where `v` are the positions of the two rays at rational times; a measurable condition (`meas_con`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Windows and points -/

/-- A countable family of closed disks. -/
def cb (q : ℕ × ℕ) : Set ℂ := Metric.closedBall (TopologicalSpace.denseSeq ℂ q.1) (1 / ((q.2 : ℝ) + 1))

theorem cb_compact (q : ℕ × ℕ) : IsCompact (cb q) := isCompact_closedBall _ _

theorem mem_iff_cb {w : ℂ} {B : Window} : w ∈ points B ↔ ∃ q, w ∈ cb q ∧ cb q ⊆ points B := by
  refine ⟨fun h => ?_, fun ⟨q, h1, h2⟩ => h2 h1⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 B.isOpen w h
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hm0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w hm0
  refine ⟨(n, m), Metric.mem_closedBall.2 hn.le, fun z hz => h1 ?_⟩
  have h2 : dist z (TopologicalSpace.denseSeq ℂ n) ≤ 1 / ((m : ℝ) + 1) := hz
  rw [dist_comm] at hn
  exact Metric.mem_ball.2 (by linarith [dist_triangle z (TopologicalSpace.denseSeq ℂ n) w])

theorem meas_cb (q : ℕ × ℕ) : MeasurableSet {B : Window | cb q ⊆ points B} := N2_3.measurableSet_subset_window (cb_compact q)

theorem meas_memw : MeasurableSet {x : ℂ × Window | x.1 ∈ points x.2} := by
  have e : {x : ℂ × Window | x.1 ∈ points x.2} = ⋃ q, {x | x.1 ∈ cb q} ∩ {x | cb q ⊆ points x.2} := by
    ext x; rw [mem_iUnion]; exact mem_iff_cb
  rw [e]
  exact MeasurableSet.iUnion fun q => (measurable_fst (cb_compact q).measurableSet).inter (measurable_snd (meas_cb q))

theorem meas_lew : MeasurableSet {x : Window × Window | x.1 ≤ x.2} := by
  have e : {x : Window × Window | x.1 ≤ x.2} = ⋂ q, {x | cb q ⊆ points x.1}ᶜ ∪ {x | cb q ⊆ points x.2} := by
    ext x
    rw [mem_iInter]
    refine ⟨fun h q => ?_, fun h w hw => ?_⟩
    · by_cases h1 : cb q ⊆ points x.1
      · exact Or.inr (h1.trans h)
      · exact Or.inl h1
    · obtain ⟨q, h1, h2⟩ := mem_iff_cb.1 hw
      exact (h q).resolve_left (fun h3 => h3 h2) h1
  rw [e]
  exact MeasurableSet.iInter fun q => (measurable_fst (meas_cb q)).compl.union (measurable_snd (meas_cb q))

theorem meas_site : MeasurableSet {U : Window | Site U} := by
  have e : {B : Window | (points B).Nonempty} = ⋃ q, {B | cb q ⊆ points B} := by
    ext B
    rw [mem_iUnion]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨q, hq⟩ => ⟨TopologicalSpace.denseSeq ℂ q.1, hq (Metric.mem_closedBall_self (by positivity))⟩⟩
    obtain ⟨q, -, h⟩ := mem_iff_cb.1 hw; exact ⟨q, h⟩
  exact measurable_out (show MeasurableSet {B : Window | (points B).Nonempty} from e ▸ MeasurableSet.iUnion meas_cb)

/-! ### The tests -/

/-- Integers, listed. -/
def zz : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm

structure Rdr where
  hit : ℕ → ℤ → RegularPair → Bool
  read : ℕ → RegularPair → Window
  le : ℕ → ℕ → RegularPair × RegularPair → Bool
  mh : ∀ i j, Measurable (hit i j)
  mr : ∀ i, Measurable (read i)
  ml : ∀ i j, Measurable (le i j)

/-- The tested pairs: label, section, lift. -/
abbrev Fam := ℕ × ℤ × ℤ → RegularPair

/-- The positions of the two rays: label, section, lift, time. -/
abbrev Pos := ℕ × ℤ × ℤ × ℚ → ℂ × ℂ

namespace Rdr

variable (R : Rdr)

/-- A lift succeeds. -/
def ok (i : ℕ) (y : Fam) (m : ℕ) : Prop := R.hit i (zz m) (y (i, 0, zz m)) = true

def ev (i : ℕ) : Set Fam := {y | ∃ m, R.ok i y m}

/-- The lift which succeeds in the section zero. -/
def ch (i : ℕ) (y : Fam) : ℤ := zz (sInf {m | R.ok i y m})

/-- The successful pair in the section `n`. -/
def su (i : ℕ) (n : ℤ) (y : Fam) : RegularPair := y (i, n, R.ch i y + n)

def dom (i : ℕ) (y : Fam) : Window := R.read i (R.su i 0 y)

/-- The labels before `i`. -/
def pr (i : ℕ) (y : Fam) (j : ℕ) : Prop := y ∈ R.ev j ∧ R.le j i (R.su j 0 y, R.su i 0 y) = true

theorem meas_ok (i m : ℕ) : MeasurableSet {y | R.ok i y m} :=
  ((R.mh i (zz m)).comp (measurable_pi_apply _)) (measurableSet_singleton true)

theorem meas_ev (i : ℕ) : MeasurableSet (R.ev i) := by
  have e : R.ev i = ⋃ m, {y | R.ok i y m} := by ext y; rw [mem_iUnion]; rfl
  rw [e]; exact MeasurableSet.iUnion fun m => R.meas_ok i m

/-- The first number with a measurable property. -/
theorem _root_.IGBlueprint.Lib.N46_2Fin.meas_first {X : Type} [MeasurableSpace X] {q : X → ℕ → Prop} (h : ∀ m, MeasurableSet {x | q x m}) :
    Measurable fun x => sInf {m | q x m} := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun x => sInf {m | q x m}) ⁻¹' {n} = ({x | q x n} ∩ ⋂ m : ℕ, ⋂ _ : m < n, {x | q x m}ᶜ) ∪
      ((⋂ m : ℕ, {x | q x m}ᶜ) ∩ {_x | n = 0}) := by
    ext x
    show sInf {m | q x m} = n ↔ _
    constructor
    · intro h1
      by_cases h2 : {m | q x m}.Nonempty
      · refine Or.inl ⟨h1 ▸ Nat.sInf_mem h2, ?_⟩
        simp only [mem_iInter]
        exact fun m hm hq => Nat.notMem_of_lt_sInf (h1.symm ▸ hm) hq
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [mem_iInter]
          exact fun m hq => h2 ⟨m, hq⟩
        · rw [not_nonempty_iff_eq_empty.1 h2, Nat.sInf_empty] at h1
          exact h1.symm
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp only [mem_iInter] at h2
        refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra hc
        exact h2 _ (not_le.1 hc) (Nat.sInf_mem (s := {m | q x m}) ⟨n, h1⟩)
      · simp only [mem_iInter] at h1
        have h3 : {m | q x m} = ∅ := eq_empty_of_forall_notMem fun m hm => h1 m hm
        rw [h3, Nat.sInf_empty]; exact h2.symm
  rw [e]
  exact ((h n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (h m).compl)).union
    ((MeasurableSet.iInter fun m => (h m).compl).inter (MeasurableSet.const _))

theorem meas_ch (i : ℕ) : Measurable (R.ch i) :=
  (measurable_from_top (f := fun m : ℕ => zz m)).comp (meas_first (R.meas_ok i))

/-- Reading a countable family at a measurable index. -/
theorem _root_.IGBlueprint.Lib.N46_2Fin.meas_at {X I Y : Type} [MeasurableSpace X] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Y] {f : I → X → Y} (hf : ∀ i, Measurable (f i)) {k : X → I} (hk : Measurable k) : Measurable fun x => f (k x) x := by
  have h : Measurable fun q : I × X => f q.1 q.2 := measurable_from_prod_countable_right hf
  exact h.comp (hk.prodMk measurable_id)

theorem meas_su (i : ℕ) (n : ℤ) : Measurable (R.su i n) :=
  meas_at (f := fun (c : ℤ) (y : Fam) => y (i, n, c + n)) (fun _ => measurable_pi_apply _) (R.meas_ch i)

theorem meas_dom (i : ℕ) : Measurable (R.dom i) := (R.mr i).comp (R.meas_su i 0)

theorem meas_pr (i j : ℕ) : MeasurableSet {y | R.pr i y j} :=
  (R.meas_ev j).inter (((R.ml j i).comp ((R.meas_su j 0).prodMk (R.meas_su i 0))) (measurableSet_singleton true))

/-- The relations. -/
structure Con (y : Fam) (v : Pos) : Prop where
  one : ∀ i n j, R.hit i j (y (i, n, j)) = true ↔ y ∈ R.ev i ∧ j = R.ch i y + n
  rd : ∀ i n, y ∈ R.ev i → R.read i (R.su i n y) = R.dom i y
  lo : ∀ i j n, y ∈ R.ev i → y ∈ R.ev j → (R.le j i (R.su j n y, R.su i n y) = true ↔ R.le j i (R.su j 0 y, R.su i 0 y) = true)
  self : ∀ i, y ∈ R.ev i → R.pr i y i
  mono : ∀ i j, y ∈ R.ev i → R.pr i y j → R.dom i y ≤ R.dom j y
  trans : ∀ i j k, y ∈ R.ev i → R.pr i y j → R.pr j y k → R.pr i y k
  site : ∀ i, y ∈ R.ev i → Site (R.dom i y)
  off : ∀ i j n q, y ∈ R.ev i → R.pr i y j →
    (v (j, n, R.ch j y + n, q)).1 ∉ points (R.dom i y) ∧ (v (j, n, R.ch j y + n, q)).2 ∉ points (R.dom i y)

theorem meas_con : MeasurableSet {x : Fam × Pos | R.Con x.1 x.2} := by
  have e : {x : Fam × Pos | R.Con x.1 x.2} =
      {x | ∀ i n j, R.hit i j (x.1 (i, n, j)) = true ↔ x.1 ∈ R.ev i ∧ j = R.ch i x.1 + n} ∩
      {x | ∀ i n, x.1 ∈ R.ev i → R.read i (R.su i n x.1) = R.dom i x.1} ∩
      {x | ∀ i j n, x.1 ∈ R.ev i → x.1 ∈ R.ev j → (R.le j i (R.su j n x.1, R.su i n x.1) = true ↔ R.le j i (R.su j 0 x.1, R.su i 0 x.1) = true)} ∩
      {x | ∀ i, x.1 ∈ R.ev i → R.pr i x.1 i} ∩ {x | ∀ i j, x.1 ∈ R.ev i → R.pr i x.1 j → R.dom i x.1 ≤ R.dom j x.1} ∩
      {x | ∀ i j k, x.1 ∈ R.ev i → R.pr i x.1 j → R.pr j x.1 k → R.pr i x.1 k} ∩ {x | ∀ i, x.1 ∈ R.ev i → Site (R.dom i x.1)} ∩
      {x | ∀ i j n q, x.1 ∈ R.ev i → R.pr i x.1 j →
        (x.2 (j, n, R.ch j x.1 + n, q)).1 ∉ points (R.dom i x.1) ∧ (x.2 (j, n, R.ch j x.1 + n, q)).2 ∉ points (R.dom i x.1)} := by
    ext x
    exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
  have hE : ∀ i, Measurable fun x : Fam × Pos => x.1 ∈ R.ev i := fun i => measurableSet_setOfPred.1 (measurable_fst (R.meas_ev i))
  have hP : ∀ i j, Measurable fun x : Fam × Pos => R.pr i x.1 j := fun i j => measurableSet_setOfPred.1 (measurable_fst (R.meas_pr i j))
  have hB : ∀ f : Fam → Bool, Measurable f → Measurable fun x : Fam × Pos => f x.1 = true := fun f hf =>
    measurableSet_setOfPred.1 ((hf.comp measurable_fst) (measurableSet_singleton true))
  have hle : ∀ i j n, Measurable fun x : Fam × Pos => R.le j i (R.su j n x.1, R.su i n x.1) = true := fun i j n =>
    hB (fun y => R.le j i (R.su j n y, R.su i n y)) ((R.ml j i).comp ((R.meas_su j n).prodMk (R.meas_su i n)))
  rw [e]
  refine ((((((((measurableSet_setOfPred.2 ?_).inter (measurableSet_setOfPred.2 ?_)).inter (measurableSet_setOfPred.2 ?_)).inter
    (measurableSet_setOfPred.2 ?_)).inter (measurableSet_setOfPred.2 ?_)).inter (measurableSet_setOfPred.2 ?_)).inter (measurableSet_setOfPred.2 ?_))).inter
      (measurableSet_setOfPred.2 ?_)
  · refine Measurable.forall fun i => Measurable.forall fun n => Measurable.forall fun j => Measurable.iff ?_ ((hE i).and ?_)
    · exact hB (fun y => R.hit i j (y (i, n, j))) ((R.mh i j).comp (measurable_pi_apply _))
    · have h1 : Measurable fun x : Fam × Pos => R.ch i x.1 + n := ((R.meas_ch i).comp measurable_fst).add_const n
      have h2 : MeasurableSet {x : Fam × Pos | j = R.ch i x.1 + n} := by
        have := h1 (measurableSet_singleton j)
        rwa [show (fun x : Fam × Pos => R.ch i x.1 + n) ⁻¹' {j} = {x : Fam × Pos | j = R.ch i x.1 + n} by ext x; exact eq_comm] at this
      exact measurableSet_setOfPred.1 h2
  · refine Measurable.forall fun i => Measurable.forall fun n => (hE i).imp ?_
    have h1 : MeasurableSet {x : Fam × Pos | R.read i (R.su i n x.1) ≤ R.dom i x.1} :=
      (((R.mr i).comp ((R.meas_su i n).comp measurable_fst)).prodMk ((R.meas_dom i).comp measurable_fst)) meas_lew
    have h2 : MeasurableSet {x : Fam × Pos | R.dom i x.1 ≤ R.read i (R.su i n x.1)} :=
      (((R.meas_dom i).comp measurable_fst).prodMk ((R.mr i).comp ((R.meas_su i n).comp measurable_fst))) meas_lew
    refine measurableSet_setOfPred.1 ?_
    rw [show {x : Fam × Pos | R.read i (R.su i n x.1) = R.dom i x.1} = {x : Fam × Pos | R.read i (R.su i n x.1) ≤ R.dom i x.1} ∩
      {x : Fam × Pos | R.dom i x.1 ≤ R.read i (R.su i n x.1)} by ext x; exact le_antisymm_iff]
    exact h1.inter h2
  · exact Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun n => (hE i).imp ((hE j).imp ((hle i j n).iff (hle i j 0)))
  · exact Measurable.forall fun i => (hE i).imp (hP i i)
  · exact Measurable.forall fun i => Measurable.forall fun j => (hE i).imp ((hP i j).imp (measurableSet_setOfPred.1
      ((((R.meas_dom i).comp measurable_fst).prodMk ((R.meas_dom j).comp measurable_fst)) meas_lew)))
  · exact Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun k => (hE i).imp ((hP i j).imp ((hP j k).imp (hP i k)))
  · exact Measurable.forall fun i => (hE i).imp (measurableSet_setOfPred.1 (((R.meas_dom i).comp measurable_fst) meas_site))
  · refine Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun n => Measurable.forall fun q => (hE i).imp ((hP i j).imp ?_)
    have h1 : Measurable fun x : Fam × Pos => x.2 (j, n, R.ch j x.1 + n, q) :=
      meas_at (f := fun (c : ℤ) (x : Fam × Pos) => x.2 (j, n, c + n, q)) (fun _ => (measurable_pi_apply _).comp measurable_snd)
        ((R.meas_ch j).comp measurable_fst)
    have hD : Measurable fun x : Fam × Pos => R.dom i x.1 := (R.meas_dom i).comp measurable_fst
    exact (measurableSet_setOfPred.1 (((measurable_fst.comp h1).prodMk hD) meas_memw)).not.and
      (measurableSet_setOfPred.1 (((measurable_snd.comp h1).prodMk hD) meas_memw)).not

end Rdr

end IGBlueprint.Lib.N46_2Fin
