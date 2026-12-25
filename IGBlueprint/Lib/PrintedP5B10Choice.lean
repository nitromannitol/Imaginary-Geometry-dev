import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N30_5FinMkRun
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.Floor

/-!
# IG IV, Theorem 1.7, last part: one reading on the whole space

The readings on the event where the stopping time vanishes and on the events where it is at least a
positive size are glued to a single reading on the whole space.

The events are indexed by the natural numbers: the index zero stands for the size zero, and the index
`n + 1` for the size `1 / (n + 1)`. Every field is assigned the index `kOf (T f)`, which is read from the
stopped line, since the size of the stopped line is the stopping time. On each piece the record agrees
almost surely with the record of the matching reading, so the conditional expectations agree there. The
integers of the record are measurable functions of the field only almost everywhere, so a measurable
version is chosen for each index.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PrintedP5.PrintedP5B10Choice

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Arcy rayOf pathOf measurable_pathOf pathOf_ray)
open IGBlueprint.Lib.N29_12Fin (Pt)

/-- The type of the records: the two lines and two integers. -/
abbrev RecordT := ((ℚ → Option Curve) × Curve) × ℤ × ℤ

/-- The reference size with index `n`. -/
def qOf (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem qOf_pos (n : ℕ) : 0 < qOf n := by
  unfold qOf
  positivity

/-- The index of a size `s`: zero for a size which is not positive, otherwise one more than a natural number
whose reference size is at most `s`. -/
def kOf (s : ℝ) : ℕ := if 0 < s then ⌈1 / s⌉₊ + 1 else 0

theorem measurable_kOf : Measurable kOf := by
  have h1 : Measurable fun s : ℝ => ⌈1 / s⌉₊ := (by fun_prop : Measurable fun s : ℝ => 1 / s).nat_ceil
  have h2 : Measurable fun s : ℝ => ⌈1 / s⌉₊ + 1 := (measurable_of_countable fun n : ℕ => n + 1).comp h1
  show Measurable fun s : ℝ => if 0 < s then ⌈1 / s⌉₊ + 1 else 0
  exact Measurable.ite measurableSet_Ioi h2 measurable_const

/-- The reference size of the index of a positive size `s` is at most `s`. -/
theorem qOf_ceil_le {s : ℝ} (hs : 0 < s) : qOf ⌈1 / s⌉₊ ≤ s := by
  unfold qOf
  have h1 : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  calc 1 / ((⌈1 / s⌉₊ : ℝ) + 1) ≤ 1 / (1 / s) := one_div_le_one_div_of_le (by positivity) h1
    _ = s := one_div_one_div s

/-- The events of the pieces: the time zero, and the times at least a reference size. -/
def ev (b : Background) (T : Fld b.U → ℝ) : ℕ → Set (Fld b.U)
  | 0 => {f | T f = 0}
  | n + 1 => {f | qOf n ≤ T f}

/-- The integers of the record on the pieces. -/
def js (b : Background) (F₁ F₂ : Fld b.U → OffRay) (N₁ N₂ : ℝ → Fld b.U → ℤ) : ℕ → Fld b.U → ℤ × ℤ
  | 0 => fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)
  | n + 1 => stoppedHeights b F₁ F₂ N₁ N₂ (qOf n)

/-- The index read from a record: the index of the size of its stopped line. -/
def kRec (x : RecordT) : ℕ := kOf (Curve.clock x.1.2.rep 1)

theorem measurable_kRec : Measurable kRec :=
  measurable_kOf.comp ((IGBlueprint.Lib.CurveRepMeasurable.measurable_clock 1).comp
    (IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp (measurable_snd.comp measurable_fst)))

/-- A field with a nonnegative time lies in the event of the index of its time. -/
theorem mem_ev {b : Background} {T : Fld b.U → ℝ} {f : Fld b.U} (hf : 0 ≤ T f) :
    f ∈ ev b T (kOf (T f)) := by
  rcases hf.lt_or_eq with h | h
  · rw [kOf, ite_eq_left h]
    show qOf ⌈1 / T f⌉₊ ≤ T f
    exact qOf_ceil_le h
  · have hn : ¬ 0 < T f := by
      rw [← h]
      exact lt_irrefl 0
    rw [kOf, ite_eq_right hn]
    exact h.symm

variable {b : Background} {F₁ F₂ : Fld b.U → OffRay} {N₁ N₂ : ℝ → Fld b.U → ℤ}

/-- The second integer does not depend on the piece. -/
theorem js_snd (n : ℕ) (f : Fld b.U) :
    (js b F₁ F₂ N₁ N₂ n f).2 = (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2 := by
  cases n with
  | zero => rfl
  | succ n =>
    show (stoppedHeights b F₁ F₂ N₁ N₂ (qOf n) f).2 = (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2
    unfold stoppedHeights seenHeights
    split_ifs <;> rfl

/-- In the plane the second integer vanishes. -/
theorem stoppedHeights_snd (hU : b.U = ⊤) (q : ℝ) (f : Fld b.U) :
    (stoppedHeights b F₁ F₂ N₁ N₂ q f).2 = 0 := by
  simp only [stoppedHeights, seenHeights, ite_eq_left hU]

/-- The smallest natural number with a measurable property is a measurable function, with the value zero if
there is none. -/
theorem measurable_sInf_nat {α : Type*} [MeasurableSpace α] {P : α → ℕ → Prop}
    (hP : ∀ j, MeasurableSet {x | P x j}) : Measurable fun x => sInf {j | P x j} := by
  have hQ : ∀ x, ∃ j, P x j ∨ ∀ i, ¬ P x i := fun x => by
    by_cases h : ∃ i, P x i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hm : ∀ k, MeasurableSet {x | P x k ∨ ∀ i, ¬ P x i} := fun k => by
    have e : {x | P x k ∨ ∀ i, ¬ P x i} = {x | P x k} ∪ ⋂ i, {x | P x i}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_iInter, mem_compl_iff]
    rw [e]
    exact (hP k).union (MeasurableSet.iInter fun i => (hP i).compl)
  convert measurable_find hQ hm using 1
  funext x
  by_cases h : ∃ i, P x i
  · have hs : P x (sInf {j | P x j}) := Nat.sInf_mem (s := {j | P x j}) h
    apply le_antisymm
    · rcases Nat.find_spec (hQ x) with h1 | h1
      · exact Nat.sInf_le h1
      · exact absurd h (not_exists.2 h1)
    · exact Nat.find_min' (hQ x) (Or.inl hs)
  · have e : {j | P x j} = ∅ := by
      ext j
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hj => h ⟨j, hj⟩
    rw [e, Nat.sInf_empty]
    exact (Nat.le_zero.mp (Nat.find_min' (hQ x) (Or.inr (not_exists.1 h)))).symm

/-- The index `j` is admissible for the path `y` below `q`: its reference size is at most `q` and is attained
by the ray of `y`, which is a local arc at every positive time. -/
def Adm (q : ℝ) (y : Pt) (j : ℕ) : Prop :=
  1 / ((j : ℝ) + 1) ≤ q ∧ (y, 1 / ((j : ℝ) + 1)) ∈ PassStop.reach

theorem adm_iff {a : OffRay} (ha : Arcy a) (q : ℝ) (j : ℕ) :
    Adm q (pathOf a) j ↔ (1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1)) := by
  have h1 : rayOf (pathOf a) = a := pathOf_ray ha.1
  show (1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, Arcy (rayOf (pathOf a)) ∧ 0 ≤ t ∧
      (rayOf (pathOf a)).size t = 1 / ((j : ℝ) + 1)) ↔ _
  rw [h1]
  constructor
  · rintro ⟨hq, t, -, ht, hs⟩
    exact ⟨hq, t, ht, hs⟩
  · rintro ⟨hq, t, ht, hs⟩
    exact ⟨hq, t, ha, ht, hs⟩

/-- A height read at the reference size of a measurable line is almost everywhere measurable, when almost
every line is a local arc at every positive time. -/
theorem aemeasurable_height {F : Fld b.U → OffRay} (hF : Measurable F) (ha : ∀ᵐ f ∂b.law, Arcy (F f))
    {N : ℝ → Fld b.U → ℤ} (hN : ∀ q, Measurable (N q)) (q : ℝ) :
    AEMeasurable (fun f => N (refSize (F f) q) f) b.law := by
  have hP : ∀ j, MeasurableSet {f | Adm q (pathOf (F f)) j} := fun j => by
    have h1 : MeasurableSet ((fun f => (pathOf (F f), 1 / ((j : ℝ) + 1))) ⁻¹' PassStop.reach) :=
      ((measurable_pathOf.comp hF).prodMk measurable_const) PassStop.measurableSet_reach
    have h2 : MeasurableSet {f : Fld b.U | 1 / ((j : ℝ) + 1) ≤ q} := MeasurableSet.const _
    exact h2.inter h1
  have hi : Measurable fun f => sInf {j : ℕ | Adm q (pathOf (F f)) j} := measurable_sInf_nat hP
  have hG : Measurable fun z : Fld b.U × ℕ => N (1 / ((z.2 : ℝ) + 1)) z.1 :=
    measurable_from_prod_countable_left fun j => hN (1 / ((j : ℝ) + 1))
  refine ⟨fun f => N (1 / (((sInf {j : ℕ | Adm q (pathOf (F f)) j} : ℕ) : ℝ) + 1)) f,
    hG.comp (measurable_id.prodMk hi), ?_⟩
  filter_upwards [ha] with f hf
  have hS : {j : ℕ | Adm q (pathOf (F f)) j} =
      {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = 1 / ((j : ℝ) + 1)} := by
    ext j
    exact adm_iff hf q j
  exact congrArg (fun j : ℕ => N (1 / ((j : ℝ) + 1)) f) (congrArg sInf hS).symm

/-- The seen heights are almost everywhere measurable. -/
theorem aemeasurable_stoppedHeights (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (ha₁ : ∀ᵐ f ∂b.law, Arcy (F₁ f)) (ha₂ : ∀ᵐ f ∂b.law, Arcy (F₂ f))
    (hN₁ : ∀ q, Measurable (N₁ q)) (hN₂ : ∀ q, Measurable (N₂ q)) (q : ℝ) :
    AEMeasurable (stoppedHeights b F₁ F₂ N₁ N₂ q) b.law := by
  have h := (aemeasurable_height hF₁ ha₁ hN₁ q).prodMk (aemeasurable_height hF₂ ha₂ hN₂ 1)
  have h2 := (measurable_of_countable fun z : ℤ × ℤ => seenHeights b z.1 z.2).comp_aemeasurable h
  exact h2

/-- The integers of every piece are almost everywhere measurable. -/
theorem aemeasurable_js (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (ha₁ : ∀ᵐ f ∂b.law, Arcy (F₁ f)) (ha₂ : ∀ᵐ f ∂b.law, Arcy (F₂ f))
    (hN₁ : ∀ q, Measurable (N₁ q)) (hN₂ : ∀ q, Measurable (N₂ q)) (n : ℕ) :
    AEMeasurable (js b F₁ F₂ N₁ N₂ n) b.law := by
  have h1 := aemeasurable_stoppedHeights hF₁ hF₂ ha₁ ha₂ hN₁ hN₂
  cases n with
  | zero =>
    have h2 := (aemeasurable_const : AEMeasurable (fun _ : Fld b.U => (0 : ℤ)) b.law).prodMk
      (measurable_snd.comp_aemeasurable (h1 1))
    exact h2
  | succ n => exact h1 (qOf n)

/-- **Gluing conditional expectations.** Let countably many events cover the space, and let each of them have
the same traces in a σ-algebra `m` and in a σ-algebra `m' i`. If on each event the conditional expectation
given `m' i` is a function without zeros, then on that event the conditional expectation given `m` is the same
function. No finiteness of the measure is assumed: an event on which the conditional expectation does not
vanish is null unless the measure is σ-finite on `m' i`, and this makes the measure σ-finite on `m`. -/
theorem glue {Ω ι : Type} [Countable ι] [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {m' : ι → MeasurableSpace Ω} (hm : m ≤ m0) (hm' : ∀ i, m' i ≤ m0)
    {A : ι → Set Ω} (hA : ⋃ i, A i = univ) (hAm : ∀ i, MeasurableSet[m] (A i))
    (htr : ∀ i t, MeasurableSet[m] (A i ∩ t) ↔ MeasurableSet[m' i] (A i ∩ t))
    {g : Ω → ℂ} {c : ι → Ω → ℂ} (hc : ∀ i x, c i x ≠ 0)
    (hg : ∀ i, ∀ᵐ x ∂μ, x ∈ A i → condExp (m' i) μ g x = c i x) (i : ι) :
    ∀ᵐ x ∂μ, x ∈ A i → condExp m μ g x = c i x := by
  have hAm' : ∀ i, MeasurableSet[m' i] (A i) := fun i => by
    have h1 : MeasurableSet[m] (A i ∩ univ) := by
      rw [inter_univ]
      exact hAm i
    have h2 := (htr i univ).1 h1
    rwa [inter_univ] at h2
  have key : ∀ i, μ (A i) = 0 ∨ SigmaFinite (μ.trim (hm' i)) := fun i => by
    by_cases hs : SigmaFinite (μ.trim (hm' i))
    · exact Or.inr hs
    · left
      have h0 : condExp (m' i) μ g = 0 := condExp_of_not_sigmaFinite (hm' i) hs
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hg i] with x hx hxA
      have h1 := hx hxA
      rw [h0] at h1
      exact hc i x h1.symm
  have hcov : ∀ i, ∃ s : ℕ → Set Ω, (∀ n, MeasurableSet[m] (s n) ∧ μ (s n) < ∞) ∧ ⋃ n, s n = A i := by
    intro i
    rcases key i with h0 | hσ
    · refine ⟨fun _ => A i, fun _ => ⟨hAm i, ?_⟩, iUnion_const _⟩
      show μ (A i) < ∞
      rw [h0]
      exact ENNReal.zero_lt_top
    · have := hσ
      refine ⟨fun n => A i ∩ spanningSets (μ.trim (hm' i)) n, fun n => ?_, ?_⟩
      · have h1 : MeasurableSet[m' i] (A i ∩ spanningSets (μ.trim (hm' i)) n) :=
          (hAm' i).inter (measurableSet_spanningSets _ n)
        refine ⟨(htr i _).2 h1, ?_⟩
        calc μ (A i ∩ spanningSets (μ.trim (hm' i)) n)
            = μ.trim (hm' i) (A i ∩ spanningSets (μ.trim (hm' i)) n) :=
              (trim_measurableSet_eq (hm' i) h1).symm
          _ ≤ μ.trim (hm' i) (spanningSets (μ.trim (hm' i)) n) := measure_mono inter_subset_right
          _ < ∞ := measure_spanningSets_lt_top _ n
      · show ⋃ n, A i ∩ spanningSets (μ.trim (hm' i)) n = A i
        rw [← inter_iUnion, iUnion_spanningSets (μ.trim (hm' i)), inter_univ]
  choose s hs hsU using hcov
  have : SigmaFinite (μ.trim hm) := by
    refine Measure.sigmaFinite_of_countable (S := range fun z : ι × ℕ => s z.1 z.2) (countable_range _) ?_ ?_
    · rintro _ ⟨z, rfl⟩
      show μ.trim hm (s z.1 z.2) < ∞
      rw [trim_measurableSet_eq hm (hs z.1 z.2).1]
      exact (hs z.1 z.2).2
    · refine eq_univ_of_forall fun x => ?_
      have hx : x ∈ ⋃ i, A i := by
        rw [hA]
        exact mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [← hsU i] at hi
      obtain ⟨n, hn⟩ := mem_iUnion.1 hi
      exact mem_sUnion.2 ⟨s i n, ⟨(i, n), rfl⟩, hn⟩
  rcases key i with h0 | hσi
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxA using absurd hxA hx
  · have := hσi
    have h1 : condExp m μ g =ᵐ[μ.restrict (A i)] condExp (m' i) μ g :=
      condExp_ae_eq_restrict_of_measurableSpace_eq_on hm (hm' i) (hAm i) (htr i)
    have h2 : ∀ᵐ x ∂μ, x ∈ A i → condExp m μ g x = condExp (m' i) μ g x :=
      (ae_restrict_iff' (hm _ (hAm i))).1 h1
    filter_upwards [h2, hg i] with x hx1 hx2 hxA
    rw [hx1 hxA, hx2 hxA]

end IGBlueprint.PrintedP5.PrintedP5B10Choice

namespace IGBlueprint.PrintedP5

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont)
open PrintedP5B10Choice

/-- **One reading on the whole space.** The readings on the event where the stopping time vanishes and on the
events where it is at least a positive size glue to one reading on the whole space. Its integers are a
measurable function `K` of the field, whose second entry vanishes in the plane; the first entry is used only
where the stopping time is positive. -/
theorem exists_read_univ {b : Background} {p : Seed} {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay}
    (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    (h0 : ReadOn b p v₁ v₂ F₁ F₂ T {f | T f = 0} (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2)))
    (h : ∀ q : ℝ, 0 < q → ReadOn b p v₁ v₂ F₁ F₂ T {f | q ≤ T f} (stoppedHeights b F₁ F₂ N₁ N₂ q)) :
    ∃ K : Fld b.U → ℤ × ℤ, Measurable K ∧ (b.U = ⊤ → ∀ f, (K f).2 = 0) ∧
      ReadOn b p v₁ v₂ F₁ F₂ T univ (fun f => (if 0 < T f then (K f).1 else 0, (K f).2)) := by
  have ha₁ : ∀ᵐ f ∂b.law, Arcy (F₁ f) := hF₁.2.mono fun f hf => arcy_of_cont hf.1
  have ha₂ : ∀ᵐ f ∂b.law, Arcy (F₂ f) := hF₂.2.mono fun f hf => arcy_of_cont hf.1
  -- The reading on each piece.
  have hread : ∀ n, ReadOn b p v₁ v₂ F₁ F₂ T (ev b T n) (js b F₁ F₂ N₁ N₂ n) := by
    intro n
    cases n with
    | zero => exact h0
    | succ n => exact h (qOf n) (qOf_pos n)
  choose M hMm hcl hlaw using hread
  -- Measurable versions of the integers of the pieces.
  have hJae : ∀ n, AEMeasurable (js b F₁ F₂ N₁ N₂ n) b.law :=
    aemeasurable_js hF₁.1 hF₂.1 ha₁ ha₂ hN.fst.meas hN.snd.meas
  choose J' hJ'm hJ'e using hJae
  let K : Fld b.U → ℤ × ℤ := fun f => ((J' (kOf (T f)) f).1, if b.U = ⊤ then 0 else (J' 0 f).2)
  have hKm : Measurable K := by
    have h1 : Measurable fun z : Fld b.U × ℕ => J' z.2 z.1 :=
      measurable_from_prod_countable_left fun n => hJ'm n
    have h2 : Measurable fun f => J' (kOf (T f)) f := h1.comp (measurable_id.prodMk (measurable_kOf.comp hTm))
    have h3 : Measurable fun f : Fld b.U => if b.U = ⊤ then (0 : ℤ) else (J' 0 f).2 :=
      Measurable.ite (MeasurableSet.const _) measurable_const (hJ'm 0).snd
    exact h2.fst.prodMk h3
  refine ⟨K, hKm, fun hU _ => ite_eq_left hU, ?_⟩
  let Jst : Fld b.U → ℤ × ℤ := fun f => (if 0 < T f then (K f).1 else 0, (K f).2)
  show ReadOn b p v₁ v₂ F₁ F₂ T univ Jst
  -- Almost every field lies in the event of its index, and the index is read from the record.
  have hT0 : ∀ᵐ f ∂b.law, 0 ≤ T f := by
    filter_upwards [hTr] with f hf
    obtain ⟨t, -, ht⟩ := hf
    rw [← ht]
    exact IGBlueprint.Lib.N4_3Rep.clock_nonneg _ _
  have hev : ∀ᵐ f ∂b.law, f ∈ ev b T (kOf (T f)) := hT0.mono fun f hf => mem_ev hf
  have hlen : ∀ᵐ f ∂b.law, Curve.clock (offStopped (F₁ f) (T f)).rep 1 = T f := by
    filter_upwards [ha₁, hTr] with f hf ht
    exact clock_offStopped hf ht
  have hkR : ∀ J : Fld b.U → ℤ × ℤ, ∀ᵐ f ∂b.law, kRec (stoppedRecord b F₁ F₂ T J f) = kOf (T f) := by
    intro J
    filter_upwards [hlen] with f hf
    show kOf (Curve.clock (offStopped (F₁ f) (T f)).rep 1) = kOf (T f)
    rw [hf]
  -- The integers agree almost surely with those of the piece of the field.
  have hJall : ∀ᵐ f ∂b.law, ∀ n, js b F₁ F₂ N₁ N₂ n f = J' n f := ae_all_iff.2 hJ'e
  have hJst : ∀ᵐ f ∂b.law, Jst f = js b F₁ F₂ N₁ N₂ (kOf (T f)) f := by
    filter_upwards [hJall] with f hf
    refine Prod.ext ?_ ?_
    · show (if 0 < T f then (J' (kOf (T f)) f).1 else 0) = (js b F₁ F₂ N₁ N₂ (kOf (T f)) f).1
      by_cases hp : 0 < T f
      · rw [ite_eq_left hp, hf]
      · have hk : kOf (T f) = 0 := ite_eq_right hp
        rw [ite_eq_right hp, hk]
        rfl
    · show (if b.U = ⊤ then (0 : ℤ) else (J' 0 f).2) = (js b F₁ F₂ N₁ N₂ (kOf (T f)) f).2
      rw [← hf 0]
      simp only [js_snd]
      by_cases hU : b.U = ⊤
      · rw [ite_eq_left hU, stoppedHeights_snd hU]
      · rw [ite_eq_right hU]
  have hrec : ∀ᵐ f ∂b.law,
      stoppedRecord b F₁ F₂ T Jst f = stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ (kOf (T f))) f := by
    filter_upwards [hJst] with f hf
    show (stoppedLines b F₁ F₂ T f, Jst f) = (stoppedLines b F₁ F₂ T f, js b F₁ F₂ N₁ N₂ (kOf (T f)) f)
    rw [hf]
  -- The glued mean uses the mean of the piece read from the record.
  let Ms : RecordT → Fld b.U := fun x => M (kRec x) x
  have hMs : Measurable Ms := by
    have h1 : Measurable fun z : RecordT × ℕ => M z.2 z.1 := measurable_from_prod_countable_left fun n => hMm n
    exact h1.comp (measurable_id.prodMk measurable_kRec)
  have hMeq : ∀ᵐ f ∂b.law, Ms (stoppedRecord b F₁ F₂ T Jst f) =
      M (kOf (T f)) (stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ (kOf (T f))) f) := by
    filter_upwards [hrec, hkR Jst] with f h1 h2
    show M (kRec (stoppedRecord b F₁ F₂ T Jst f)) (stoppedRecord b F₁ F₂ T Jst f) = _
    rw [h2, h1]
  -- The events of the indices are read from every record, with the same traces.
  have hAJ : ∀ (J : Fld b.U → ℤ × ℤ) (n : ℕ), ∀ᵐ f ∂b.law,
      f ∈ {f : Fld b.U | kOf (T f) = n} ↔ stoppedRecord b F₁ F₂ T J f ∈ kRec ⁻¹' {n} := by
    intro J n
    filter_upwards [hkR J] with f hf
    show kOf (T f) = n ↔ kRec (stoppedRecord b F₁ F₂ T J f) = n
    rw [hf]
  have hAm : ∀ (J : Fld b.U → ℤ × ℤ) (n : ℕ),
      MeasurableSet[readSigma b.law (stoppedRecord b F₁ F₂ T J)] {f : Fld b.U | kOf (T f) = n} :=
    fun J n => IGBlueprint.Lib.N22_1Fin.mem_readSigma.2 ⟨(measurable_kOf.comp hTm) (measurableSet_singleton n),
      _, measurable_kRec (measurableSet_singleton n), hAJ J n⟩
  have hRn : ∀ n : ℕ, ∀ᵐ f ∂b.law, f ∈ {f : Fld b.U | kOf (T f) = n} →
      stoppedRecord b F₁ F₂ T Jst f = stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ n) f := by
    intro n
    filter_upwards [hrec] with f hf hfn
    have hfn' : kOf (T f) = n := hfn
    rw [hf, hfn']
  have htr : ∀ (n : ℕ) (t : Set (Fld b.U)),
      MeasurableSet[readSigma b.law (stoppedRecord b F₁ F₂ T Jst)] ({f : Fld b.U | kOf (T f) = n} ∩ t) ↔
        MeasurableSet[readSigma b.law (stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ n))]
          ({f : Fld b.U | kOf (T f) = n} ∩ t) :=
    fun n t => IGBlueprint.Lib.N30_5FinMk.same_trace (measurable_kRec (measurableSet_singleton n))
      (measurable_kRec (measurableSet_singleton n)) (hAJ Jst n) (hAJ _ n) (hRn n) t
  have hAU : ⋃ n : ℕ, {f : Fld b.U | kOf (T f) = n} = univ :=
    eq_univ_of_forall fun f => mem_iUnion.2 ⟨kOf (T f), show kOf (T f) = kOf (T f) from rfl⟩
  refine ⟨Ms, hMs, ?_, ?_⟩
  · -- The outer data and the values on both lines.
    have hcl' := ae_all_iff.2 hcl
    filter_upwards [hev, hMeq, hcl'] with f hf1 hf2 hf3 _
    rw [hf2]
    exact hf3 (kOf (T f)) hf1
  · -- Every test given the record is normal with the glued mean.
    intro φ hφ
    have hg : ∀ n : ℕ, ∀ᵐ f ∂b.law, f ∈ {f : Fld b.U | kOf (T f) = n} →
        condExp (readSigma b.law (stoppedRecord b F₁ F₂ T Jst)) b.law (fun g => cis (g φ)) f =
          charGaussian (M n (stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ n) f) φ)
            (greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ) := by
      refine glue (μ := b.law) (m := readSigma b.law (stoppedRecord b F₁ F₂ T Jst))
        (m' := fun n => readSigma b.law (stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ n)))
        (A := fun n => {f : Fld b.U | kOf (T f) = n}) (g := fun x => cis (x φ))
        (c := fun n f => charGaussian (M n (stoppedRecord b F₁ F₂ T (js b F₁ F₂ N₁ N₂ n) f) φ)
          (greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ))
        (IGBlueprint.Lib.N42_1Fin.readSigma_le _) (fun n => IGBlueprint.Lib.N42_1Fin.readSigma_le _)
        hAU (hAm Jst) htr (fun n f => Complex.exp_ne_zero _) ?_
      intro n
      filter_upwards [hlaw n φ hφ, hev] with f h1 h2 h3
      have h3' : kOf (T f) = n := h3
      rw [h3'] at h2
      exact h1 h2
    have hall := ae_all_iff.2 hg
    filter_upwards [hall, hMeq] with f hf1 hf2 _
    rw [hf2]
    exact hf1 (kOf (T f)) (show kOf (T f) = kOf (T f) from rfl)

end IGBlueprint.PrintedP5
