import MoT.S05M5A
import MoT.S04J0

/-!
# 5.M5, part C: the record of a labelled collection, a Borel function of the ordered collection

`recd L N r`: entry `n` is the object whose interval has the rational number number `n` as its first one, with the prefix sum as label and with the normal form `N` of the object. It is
Borel (`measurable_recd`) and depends only on the ordered collection (`recd_congr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

variable {X Z : Type}

/-! ## The record of a labelled collection -/

/-- The record: see the head of the file. -/
def recd (L : X → ℝ≥0∞) (N : X → Z) (r : RawChain X) : RawChain Z := fun n =>
  if h : ∃! i, First L r n i then (r h.choose).map fun q => ((pre L r h.choose).toReal, N q.2) else none

theorem recd_eq {L : X → ℝ≥0∞} {N : X → Z} {r : RawChain X} {n : ℕ} (h : ∃! i, First L r n i) {i : Occ r} (hi : First L r n i) :
    recd L N r n = some ((pre L r i).toReal, N (ob r i)) := by
  have e : h.choose = i := h.unique h.choose_spec.1 hi
  unfold recd
  rw [dite_eq_left h, e, eq_some r i]; rfl

theorem uniq_iso {L : X → ℝ≥0∞} {r s : RawChain X} (h : SameChain r s) {n : ℕ} (hr : ∃! i, First L r n i) : ∃! i, First L s n i := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  have hL : ∀ j, L (ob r j) = L (ob s (e j)) := fun j => by rw [h1]
  obtain ⟨i, hi, hu⟩ := hr
  refine ⟨e ⟨i, hi.1⟩, (first_iso e hL h2 ⟨i, hi.1⟩ n).1 hi, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := e.surjective ⟨j, hj.1⟩
  have h3 : First L r n k := (first_iso e hL h2 k n).2 (by rw [hk]; exact hj)
  have h4 : k = ⟨i, hi.1⟩ := Subtype.ext (hu k h3)
  rw [← h4, hk]

/-- The record depends only on the ordered collection. No exceptional set. -/
theorem recd_congr {L : X → ℝ≥0∞} {N : X → Z} {r s : RawChain X} (h : SameChain r s) : recd L N r = recd L N s := by
  funext n
  by_cases hr : ∃! i, First L r n i
  · obtain ⟨e, h1, h2⟩ := exists_iso h
    have hL : ∀ j, L (ob r j) = L (ob s (e j)) := fun j => by rw [h1]
    obtain ⟨i, hi, -⟩ := id hr
    rw [recd_eq hr (i := ⟨i, hi.1⟩) hi, recd_eq (uniq_iso h hr) ((first_iso e hL h2 ⟨i, hi.1⟩ n).1 hi), pre_iso e hL h2, h1]
  · have hs : ¬ ∃! i, First L s n i := fun h' => hr (uniq_iso h.symm h')
    unfold recd; rw [dite_eq_right hr, dite_eq_right hs]

section
variable {L : X → ℝ≥0∞} {N : X → Z} {r : RawChain X} (H : Tidy L r)
include H

/-- For a good collection the entries of the record are those of the collection, in the same order. -/
theorem exists_recd_iso : ∃ e : Occ r ≃ Occ (recd L N r), ∀ i : Occ r,
    ob (recd L N r) (e i) = N (ob r i) ∧ lab (recd L N r) (e i) = (pre L r i).toReal ∧ First L r (e i) i := by
  choose ix hix using exists_first H
  have hu : ∀ i, ∃! j, First L r (ix i) j := fun i => ⟨i, hix i, fun j hj => first_unique H hj (hix i)⟩
  have hv : ∀ i, recd L N r (ix i) = some ((pre L r i).toReal, N (ob r i)) := fun i => recd_eq (hu i) (hix i)
  have ho : ∀ i, (recd L N r (ix i)).isSome := fun i => by rw [hv]; rfl
  refine ⟨Equiv.ofBijective (fun i => ⟨ix i, ho i⟩) ⟨fun i j h => ?_, fun n => ?_⟩, fun i => ?_⟩
  · have h' : ix i = ix j := congrArg Subtype.val h
    exact Subtype.ext (first_unique H (hix i) (h' ▸ hix j))
  · obtain ⟨n, hn⟩ := n
    have h1 : ∃! i, First L r n i := by
      by_contra h'
      unfold recd at hn; rw [dite_eq_right h'] at hn; exact absurd hn (by simp)
    obtain ⟨i, hi, -⟩ := h1
    exact ⟨⟨i, hi.1⟩, Subtype.ext (first_index (hix ⟨i, hi.1⟩) hi)⟩
  · have h1 := eq_some (recd L N r) ⟨ix i, ho i⟩
    rw [show ((⟨ix i, ho i⟩ : Occ (recd L N r)) : ℕ) = ix i from rfl, hv i] at h1
    have h2 := Option.some.inj h1
    exact ⟨(congrArg Prod.snd h2).symm, (congrArg Prod.fst h2).symm, hix i⟩

end

/-! ## Measurability -/

section
variable [MeasurableSpace X] [MeasurableSpace Z] {L : X → ℝ≥0∞} {N : X → Z}

theorem measurableSet_occ (i : ℕ) : MeasurableSet {r : RawChain X | (r i).isSome} := by
  have h : Measurable fun r : RawChain X => (r i).elim false fun _ => true :=
    (S04J0.measurable_elim false measurable_const).comp (measurable_pi_apply i)
  convert h (measurableSet_singleton true) using 1
  ext r
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  cases r i <;> simp

theorem measurable_lab (i : ℕ) : Measurable fun r : RawChain X => lab r i := by
  have h : Measurable fun r : RawChain X => (r i).elim (0 : ℝ) Prod.fst := (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply i)
  convert h using 2 with r
  unfold lab; cases r i <;> rfl

theorem measurable_len (hL : Measurable L) (i : ℕ) : Measurable fun r : RawChain X => len L r i :=
  (S04J0.measurable_elim 0 (hL.comp measurable_snd)).comp (measurable_pi_apply i)

theorem measurable_pre (hL : Measurable L) (i : ℕ) : Measurable fun r : RawChain X => pre L r i :=
  Measurable.tsum fun j => Measurable.ite ((measurableSet_occ j).inter (measurableSet_lt (measurable_lab j) (measurable_lab i)))
    (measurable_len hL j) measurable_const

theorem measurableSet_hit (hL : Measurable L) (i n : ℕ) : MeasurableSet {r : RawChain X | Hit L r i n} :=
  (MeasurableSet.const _).inter ((measurableSet_lt (measurable_pre hL i) measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_pre hL i).add (measurable_len hL i))))

theorem measurableSet_first (hL : Measurable L) (n i : ℕ) : MeasurableSet {r : RawChain X | First L r n i} := by
  refine (measurableSet_occ i).inter ((measurableSet_hit hL i n).inter ?_)
  have e : {r : RawChain X | ∀ m < n, ¬ Hit L r i m} = ⋂ m, ⋂ _ : m < n, {r | Hit L r i m}ᶜ := by ext r; simp
  have h : MeasurableSet {r : RawChain X | ∀ m < n, ¬ Hit L r i m} := by
    rw [e]; exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (measurableSet_hit hL i m).compl
  exact h

theorem measurableSet_only (hL : Measurable L) (n i : ℕ) : MeasurableSet {r : RawChain X | First L r n i ∧ ∀ j, First L r n j → j = i} := by
  refine (measurableSet_first hL n i).inter ?_
  have e : {r : RawChain X | ∀ j, First L r n j → j = i} = ⋂ j, ({r | First L r n j}ᶜ ∪ {_r | j = i}) := by
    ext r; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  have h : MeasurableSet {r : RawChain X | ∀ j, First L r n j → j = i} := by
    rw [e]; exact MeasurableSet.iInter fun j => (measurableSet_first hL n j).compl.union (MeasurableSet.const _)
  exact h

theorem measurable_entry (hL : Measurable L) (hN : Measurable N) (i : ℕ) :
    Measurable fun r : RawChain X => (r i).map fun q => ((pre L r i).toReal, N q.2) := by
  intro B hB
  have h1 : Measurable fun q : ℝ × (ℝ × X) => some (q.1, N q.2.2) := measurable_some.comp (measurable_fst.prodMk (hN.comp measurable_snd.snd))
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h2 : (fun r : RawChain X => (r i).map fun q => ((pre L r i).toReal, N q.2)) = fun _ => none := by
      funext r
      cases h : r i with
      | none => rfl
      | some q => exact (hX.false q.2).elim
    rw [h2]; exact measurable_const hB
  have h3 : Measurable fun r : RawChain X => (r i).elim ((0 : ℝ), x₀) id := (S04J0.measurable_elim _ measurable_id).comp (measurable_pi_apply i)
  have h4 := h1.comp ((measurable_pre hL i).ennreal_toReal.prodMk h3)
  have h5 : Measurable fun r : RawChain X => if (r i).isSome then some ((pre L r i).toReal, N ((r i).elim ((0 : ℝ), x₀) id).2) else none :=
    Measurable.ite (measurableSet_occ i) h4 measurable_const
  convert h5 hB using 2
  funext r
  cases r i <;> simp

theorem measurable_recd (hL : Measurable L) (hN : Measurable N) : Measurable (recd L N) := by
  refine measurable_pi_iff.2 fun n B hB => ?_
  have e : (fun r => recd L N r n) ⁻¹' B =
      (⋃ i, {r | First L r n i ∧ ∀ j, First L r n j → j = i} ∩ (fun r : RawChain X => (r i).map fun q => ((pre L r i).toReal, N q.2)) ⁻¹' B) ∪
        ((⋃ i, {r | First L r n i ∧ ∀ j, First L r n j → j = i})ᶜ ∩ {_r | (none : Option (ℝ × Z)) ∈ B}) := by
    ext r
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases h : ∃! i, First L r n i
    · have e1 : recd L N r n = (r h.choose).map fun q => ((pre L r h.choose).toReal, N q.2) := dite_eq_left h
      rw [e1]
      refine ⟨fun h' => Or.inl ⟨_, h.choose_spec, h'⟩, ?_⟩
      rintro (⟨i, hi, h'⟩ | ⟨h', -⟩)
      · rwa [← h.unique h.choose_spec.1 hi.1] at h'
      · exact absurd ⟨_, h.choose_spec⟩ h'
    · have e1 : recd L N r n = none := dite_eq_right h
      rw [e1]
      refine ⟨fun h' => Or.inr ⟨h, h'⟩, ?_⟩
      rintro (⟨i, hi, -⟩ | ⟨-, h'⟩)
      · exact absurd ⟨i, hi⟩ h
      · exact h'
  rw [e]
  exact (MeasurableSet.iUnion fun i => (measurableSet_only hL n i).inter (measurable_entry hL hN i hB)).union
    ((MeasurableSet.iUnion fun i => measurableSet_only hL n i).compl.inter (MeasurableSet.const _))

theorem measurableSet_tidy (hL : Measurable L) {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet {r : RawChain X | (∀ i : Occ r, ob r i ∈ B) ∧ Tidy L r} := by
  have e : {r : RawChain X | (∀ i : Occ r, ob r i ∈ B) ∧ Tidy L r} =
      (⋂ i, (fun r : RawChain X => (r i).elim True fun q => q.2 ∈ B) ⁻¹' {True}) ∩ ((⋂ i, ({r | (r i).isSome}ᶜ ∪ {r | 0 < len L r i})) ∩
        ((⋂ i, ({r | (r i).isSome}ᶜ ∪ {r | pre L r i < ⊤})) ∩
          ⋂ i, ⋂ j, (({r | (r i).isSome} ∩ ({r | (r j).isSome} ∩ {r | lab r i = lab r j}))ᶜ ∪ {_r | i = j}))) := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff, eq_iff_iff, iff_true,
      ← imp_iff_not_or]
    refine and_congr ⟨fun h i => ?_, fun h i => ?_⟩ ⟨fun h => ⟨fun i hi => ?_, fun i hi => h.fin ⟨i, hi⟩, fun i j hij => ?_⟩,
      fun h => ⟨fun i => ?_, fun i => h.2.1 i i.2, fun i j hij => Subtype.ext (h.2.2 i j ⟨i.2, j.2, hij⟩)⟩⟩
    · by_cases hi : (r i).isSome
      · have h1 := h ⟨i, hi⟩
        rw [show r i = _ from eq_some r ⟨i, hi⟩]; exact h1
      · rw [Option.not_isSome_iff_eq_none.1 hi]; trivial
    · have h1 := h i
      rw [eq_some r i] at h1; exact h1
    · have h1 := h.pos ⟨i, hi⟩
      rwa [← len_occ L r ⟨i, hi⟩] at h1
    · exact congrArg Subtype.val (h.inj ⟨i, hij.1⟩ ⟨j, hij.2.1⟩ hij.2.2)
    · rw [← len_occ L r i]; exact h.1 i i.2
  rw [e]
  refine (MeasurableSet.iInter fun i => ?_).inter ((MeasurableSet.iInter fun i => ?_).inter ((MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)))
  · have h1 : Measurable fun q : ℝ × X => q.2 ∈ B := (measurable_mem.2 hB).comp measurable_snd
    exact (S04J0.measurable_elim True h1).comp (measurable_pi_apply i) (measurableSet_singleton True)
  · exact (measurableSet_occ i).compl.union (measurableSet_lt measurable_const (measurable_len hL i))
  · exact (measurableSet_occ i).compl.union (measurableSet_lt (measurable_pre hL i) measurable_const)
  · exact ((measurableSet_occ i).inter ((measurableSet_occ j).inter (measurableSet_eq_fun (measurable_lab i) (measurable_lab j)))).compl.union
      (MeasurableSet.const _)

end

end MoT.S05M5
