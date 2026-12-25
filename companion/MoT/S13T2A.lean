import MoT.SrfCut

/-!
# 13.V1, part A: a Borel code for ordered chains (text 07-charts 138 to 163)

Objects of a type `X` with a weight `w : X → [0,∞]` and a code `φ : X → [0,∞]`, both Borel. The bead `i` of a chain occupies the interval from
`start` (sum of the weights before it) to `start + weight`. `code` reads, at the points of one dense sequence, the start and the code of the bead which
is there; it is a Borel function of the ordered chain (`codeC`). `decode` gives back the chain if the chain is `Good`: different labels,
positive weights, finite starts, objects which are determined by their codes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

variable {X : Type}

/-! ## Reading options -/

theorem measurable_opt [MeasurableSpace X] {β : Type} [MeasurableSpace β] {f : Option X → β} (hf : Measurable fun x => f (some x)) :
    Measurable f := by
  intro B hB
  have h1 : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h2 : MeasurableSet (some '' ((fun x => f (some x)) ⁻¹' B)) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)
  by_cases h : f none ∈ B
  · convert h1.union h2 using 1
    ext o; cases o <;> simp [h]
  · convert h2 using 1
    ext o; cases o <;> simp [h]

theorem measurableSet_isSome [MeasurableSpace X] (i : ℕ) : MeasurableSet {c : RawChain X | (c i).isSome} := by
  have h : Measurable fun o : Option (ℝ × X) => o.isSome := measurable_opt measurable_const
  exact (h.comp (measurable_pi_apply i)) (measurableSet_singleton true)

theorem measurable_lab [MeasurableSpace X] (i : ℕ) : Measurable fun c : RawChain X => lab c i := by
  have h : Measurable fun o : Option (ℝ × X) => (o.map Prod.fst).getD 0 := measurable_opt measurable_fst
  exact h.comp (measurable_pi_apply i)

/-- A number read from the object `i`, `0` if there is none. -/
def at0 (f : X → ℝ≥0∞) (c : RawChain X) (i : ℕ) : ℝ≥0∞ := (c i).elim 0 fun p => f p.2

theorem measurable_at0 [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) (i : ℕ) : Measurable fun c : RawChain X => at0 f c i := by
  have h : Measurable fun o : Option (ℝ × X) => o.elim 0 fun p => f p.2 := measurable_opt (hf.comp measurable_snd)
  exact h.comp (measurable_pi_apply i)

/-! ## The code -/

/-- Weight of all objects before the object `i`. -/
def start (w : X → ℝ≥0∞) (c : RawChain X) (i : ℕ) : ℝ≥0∞ := ∑' j, if (c j).isSome ∧ lab c j < lab c i then at0 w c j else 0

/-- `x` is in the interval of the object `i`. -/
def Hit (w : X → ℝ≥0∞) (c : RawChain X) (i : ℕ) (x : ℝ≥0∞) : Prop := (c i).isSome ∧ start w c i < x ∧ x < start w c i + at0 w c i

def code (w φ : X → ℝ≥0∞) (c : RawChain X) (n : ℕ) : ℝ≥0∞ × ℝ≥0∞ :=
  (⨆ i, if Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n) then start w c i else 0,
    ⨆ i, if Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n) then at0 φ c i else 0)

def decode (dec : ℝ≥0∞ → X) (z : ℕ → ℝ≥0∞ × ℝ≥0∞) : RawChain X := fun n =>
  if (z n).2 ≠ 0 ∧ ∀ m < n, (z m).2 ≠ 0 → (z m).1 ≠ (z n).1 then some ((z n).1.toReal, dec (z n).2) else none

section Meas
variable [MeasurableSpace X] {w φ : X → ℝ≥0∞} {dec : ℝ≥0∞ → X}

theorem measurable_start (hw : Measurable w) (i : ℕ) : Measurable fun c => start w c i :=
  Measurable.tsum fun j => Measurable.ite ((measurableSet_isSome j).inter (measurableSet_lt (measurable_lab j) (measurable_lab i)))
    (measurable_at0 hw j) measurable_const

theorem measurableSet_hit (hw : Measurable w) (i : ℕ) (x : ℝ≥0∞) : MeasurableSet {c | Hit w c i x} :=
  (measurableSet_isSome i).inter ((measurableSet_lt (measurable_start hw i) measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_start hw i).add (measurable_at0 hw i))))

theorem measurable_code (hw : Measurable w) (hφ : Measurable φ) : Measurable (code w φ) := by
  refine measurable_pi_iff.2 fun n => Measurable.prodMk ?_ ?_
  · exact Measurable.iSup fun i => Measurable.ite (measurableSet_hit hw i _) (measurable_start hw i) measurable_const
  · exact Measurable.iSup fun i => Measurable.ite (measurableSet_hit hw i _) (measurable_at0 hφ i) measurable_const

theorem measurable_decode (hd : Measurable dec) : Measurable (decode dec) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : ∀ m, Measurable fun z : ℕ → ℝ≥0∞ × ℝ≥0∞ => (z m).1 := fun m => measurable_fst.comp (measurable_pi_apply m)
  have h2 : ∀ m, Measurable fun z : ℕ → ℝ≥0∞ × ℝ≥0∞ => (z m).2 := fun m => measurable_snd.comp (measurable_pi_apply m)
  have h3 : ∀ m, MeasurableSet {z : ℕ → ℝ≥0∞ × ℝ≥0∞ | (z m).2 ≠ 0} := fun m => (h2 m) (measurableSet_singleton 0).compl
  refine Measurable.ite ?_ (measurable_some.comp ((h1 n).ennreal_toReal.prodMk (hd.comp (h2 n)))) measurable_const
  refine (h3 n).inter ?_
  have e : {z : ℕ → ℝ≥0∞ × ℝ≥0∞ | ∀ m < n, (z m).2 ≠ 0 → (z m).1 ≠ (z n).1} =
      ⋂ m, ⋂ (_ : m < n), ({z | (z m).2 ≠ 0}ᶜ ∪ {z | (z m).1 = (z n).1}ᶜ) := by
    ext z; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or, ne_eq]
  refine (congrArg MeasurableSet e).mpr ?_
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (h3 m).compl.union (measurableSet_eq_fun (h1 m) (h1 n)).compl
end Meas

/-! ## The code is the same for the same ordered chain -/

theorem iSup_some (c : RawChain X) (F : ℕ → ℝ≥0∞) (h : ∀ i, ¬ (c i).isSome → F i = 0) : ⨆ i, F i = ⨆ i : {i // (c i).isSome}, F i :=
  le_antisymm (iSup_le fun i => by
    by_cases hi : (c i).isSome
    · exact le_iSup (fun i : {i // (c i).isSome} => F i) ⟨i, hi⟩
    · rw [h i hi]; exact zero_le) (iSup_le fun i => le_iSup F i)

theorem tsum_some (c : RawChain X) (F : ℕ → ℝ≥0∞) (h : ∀ i, ¬ (c i).isSome → F i = 0) : ∑' i, F i = ∑' i : {i // (c i).isSome}, F i :=
  (tsum_subtype_eq_of_support_subset (f := F) (s := {i | (c i).isSome}) fun i hi => by by_contra h'; exact hi (h i h')).symm

theorem lab_get (c : RawChain X) {i : ℕ} (hi : (c i).isSome) : lab c i = ((c i).get hi).1 := by
  unfold lab; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hi; simp [hp]

theorem at0_get (f : X → ℝ≥0∞) (c : RawChain X) {i : ℕ} (hi : (c i).isSome) : at0 f c i = f ((c i).get hi).2 := by
  unfold at0; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hi; simp [hp]

section Same
variable {w φ : X → ℝ≥0∞} {c c' : RawChain X}

theorem start_same (e : {n // (c n).isSome} ≃ {n // (c' n).isSome}) (h1 : ∀ (f : X → ℝ≥0∞) n, at0 f c n.1 = at0 f c' (e n).1)
    (h2 : ∀ n m, lab c n.1 < lab c m.1 ↔ lab c' (e n).1 < lab c' (e m).1) (i : {n // (c n).isSome}) : start w c i.1 = start w c' (e i).1 := by
  unfold start
  rw [tsum_some c _ fun i hi => ite_eq_right fun h => hi h.1, tsum_some c' _ fun i hi => ite_eq_right fun h => hi h.1, ← e.tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [j.2, (e j).2, true_and, h2 j i, h1 w j]

theorem code_same (h : SameChain c c') : code w φ c = code w φ c' := by
  obtain ⟨e, h1, h2⟩ := h
  have a1 : ∀ (f : X → ℝ≥0∞) n, at0 f c n.1 = at0 f c' (e n).1 := fun f n => by rw [at0_get f c n.2, at0_get f c' (e n).2, h1 n]
  have a2 : ∀ n m, lab c n.1 < lab c m.1 ↔ lab c' (e n).1 < lab c' (e m).1 := fun n m => by
    rw [lab_get c n.2, lab_get c m.2, lab_get c' (e n).2, lab_get c' (e m).2]; exact h2 n m
  have a3 := start_same (w := w) e a1 a2
  have a4 : ∀ i x, Hit w c i.1 x ↔ Hit w c' (e i).1 x := fun i x => by
    unfold Hit; rw [a3 i, a1 w i]; simp only [i.2, (e i).2]
  funext n
  unfold code
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [iSup_some c _ fun i hi => ite_eq_right fun h => hi h.1, iSup_some c' _ fun i hi => ite_eq_right fun h => hi h.1, ← e.iSup_comp]
    exact iSup_congr fun i => by simp only [a4 i, a3 i]
  · dsimp only
    rw [iSup_some c _ fun i hi => ite_eq_right fun h => hi h.1, iSup_some c' _ fun i hi => ite_eq_right fun h => hi h.1, ← e.iSup_comp]
    exact iSup_congr fun i => by simp only [a4 i, a1 φ i]
end Same

/-! ## Good chains are read back from their code -/

/-- What makes a chain readable from its code. `S`: the objects which are determined by their codes. -/
structure Good (w : X → ℝ≥0∞) (S : Set X) (c : RawChain X) : Prop where
  labels : ∀ i j, (c i).isSome → (c j).isSome → lab c i = lab c j → i = j
  pos : ∀ i, (c i).isSome → 0 < at0 w c i
  fin : ∀ i, (c i).isSome → start w c i < ⊤
  mem : ∀ i p, c i = some p → p.2 ∈ S

section Read
variable {w φ : X → ℝ≥0∞} {S : Set X} {c : RawChain X} {dec : ℝ≥0∞ → X}

theorem start_add_le {i j : ℕ} (hi : (c i).isSome) (h : lab c i < lab c j) : start w c i + at0 w c i ≤ start w c j := by
  have e : at0 w c i = ∑' k, if k = i then at0 w c i else 0 := (tsum_ite_eq i fun _ => at0 w c i).symm
  unfold start
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk; simp [hi, h]
  · by_cases h2 : (c k).isSome ∧ lab c k < lab c i
    · simp [hk, h2.1, h2.2, h2.2.trans h]
    · simp [hk, h2]

theorem Good.start_lt (h : Good w S c) {i j : ℕ} (hi : (c i).isSome) (hl : lab c i < lab c j) : start w c i < start w c j :=
  (ENNReal.lt_add_right (h.fin i hi).ne (h.pos i hi).ne').trans_le (start_add_le hi hl)

theorem Good.start_lt_iff (h : Good w S c) {i j : ℕ} (hi : (c i).isSome) (hj : (c j).isSome) : lab c i < lab c j ↔ start w c i < start w c j := by
  refine ⟨h.start_lt hi, fun hs => ?_⟩
  rcases lt_trichotomy (lab c i) (lab c j) with h1 | h1 | h1
  · exact h1
  · rw [h.labels i j hi hj h1] at hs; exact absurd hs (lt_irrefl _)
  · exact absurd hs (h.start_lt hj h1).not_gt

theorem Good.start_inj (h : Good w S c) {i j : ℕ} (hi : (c i).isSome) (hj : (c j).isSome) (e : start w c i = start w c j) : i = j := by
  rcases lt_trichotomy (lab c i) (lab c j) with h1 | h1 | h1
  · exact absurd e (h.start_lt hi h1).ne
  · exact h.labels i j hi hj h1
  · exact absurd e (h.start_lt hj h1).ne'

theorem Good.hit_unique (h : Good w S c) {i j : ℕ} {x : ℝ≥0∞} (hi : Hit w c i x) (hj : Hit w c j x) : i = j := by
  rcases lt_trichotomy (lab c i) (lab c j) with h1 | h1 | h1
  · exact absurd (hi.2.2.trans_le (start_add_le hi.1 h1)) hj.2.1.not_gt
  · exact h.labels i j hi.1 hj.1 h1
  · exact absurd (hj.2.2.trans_le (start_add_le hj.1 h1)) hi.2.1.not_gt

theorem Good.exists_hit (h : Good w S c) {i : ℕ} (hi : (c i).isSome) : ∃ n, Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n) := by
  have h1 : (Ioo (start w c i) (start w c i + at0 w c i)).Nonempty := nonempty_Ioo.2 (ENNReal.lt_add_right (h.fin i hi).ne (h.pos i hi).ne')
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0∞).exists_mem_open isOpen_Ioo h1
  exact ⟨n, hi, hn⟩

theorem Good.iSup_hit (h : Good w S c) {i n : ℕ} (hi : Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n)) (F : ℕ → ℝ≥0∞) :
    (⨆ j, if Hit w c j (TopologicalSpace.denseSeq ℝ≥0∞ n) then F j else 0) = F i := by
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i (by rw [ite_eq_left hi]))
  split_ifs with hj
  · rw [h.hit_unique hi hj]
  · exact zero_le

theorem Good.code_hit (h : Good w S c) {i n : ℕ} (hi : Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n)) :
    code w φ c n = (start w c i, at0 φ c i) := Prod.ext (h.iSup_hit hi _) (h.iSup_hit hi _)

theorem code_snd {n : ℕ} (h : (code w φ c n).2 ≠ 0) : ∃ i, Hit w c i (TopologicalSpace.denseSeq ℝ≥0∞ n) := by
  by_contra hc
  push Not at hc
  exact h (by simp [code, hc])

/-- **The chain is read back from its code.** -/
theorem Good.decode (h : Good w S c) (hφ : ∀ x ∈ S, φ x ≠ 0 ∧ dec (φ x) = x) : SameChain c (decode dec (code w φ c)) := by
  have hne : ∀ i, (c i).isSome → at0 φ c i ≠ 0 ∧ ∀ hi : (c i).isSome, dec (at0 φ c i) = ((c i).get hi).2 := fun i hi => by
    have := hφ _ (h.mem i ((c i).get hi) (Option.some_get hi).symm)
    rw [at0_get φ c hi]; exact ⟨this.1, fun _ => this.2⟩
  let N : {i // (c i).isSome} → ℕ := fun i => Nat.find (h.exists_hit i.2)
  have hN : ∀ i, Hit w c i.1 (TopologicalSpace.denseSeq ℝ≥0∞ (N i)) := fun i => Nat.find_spec (h.exists_hit i.2)
  have hD : ∀ i, MoT.S13T2.decode dec (code w φ c) (N i) = some ((start w c i.1).toReal, dec (at0 φ c i.1)) := fun i => by
    unfold MoT.S13T2.decode
    rw [ite_eq_left, h.code_hit (hN i)]
    refine ⟨by rw [h.code_hit (hN i)]; exact (hne i.1 i.2).1, fun m hm hm0 e => ?_⟩
    obtain ⟨j, hj⟩ := code_snd hm0
    rw [h.code_hit hj, h.code_hit (hN i)] at e
    have hij := h.start_inj hj.1 i.2 e
    subst hij
    exact Nat.find_min (h.exists_hit i.2) hm hj
  let E : {i // (c i).isSome} → {n // (MoT.S13T2.decode dec (code w φ c) n).isSome} := fun i => ⟨N i, by rw [hD i]; rfl⟩
  have hinj : Function.Injective E := fun i j e => by
    have e' : N i = N j := congrArg Subtype.val e
    refine Subtype.ext (h.hit_unique (hN i) ?_)
    rw [e']; exact hN j
  have hsur : Function.Surjective E := by
    rintro ⟨n, hn⟩
    have hc : (code w φ c n).2 ≠ 0 ∧ ∀ m < n, (code w φ c m).2 ≠ 0 → (code w φ c m).1 ≠ (code w φ c n).1 := by
      by_contra hc
      unfold MoT.S13T2.decode at hn
      rw [ite_eq_right hc] at hn
      exact absurd hn (by simp)
    obtain ⟨i, hi⟩ := code_snd hc.1
    refine ⟨⟨i, hi.1⟩, Subtype.ext ?_⟩
    refine le_antisymm (Nat.find_min' _ hi) (not_lt.1 fun hlt => ?_)
    have h1 := hN ⟨i, hi.1⟩
    refine hc.2 _ hlt ?_ ?_
    · rw [h.code_hit h1]; exact (hne i hi.1).1
    · rw [h.code_hit h1, h.code_hit hi]
  have hg : ∀ i, (MoT.S13T2.decode dec (code w φ c) (E i).1).get (E i).2 = ((start w c i.1).toReal, dec (at0 φ c i.1)) := fun i =>
    Option.some_injective _ ((Option.some_get _).trans (hD i))
  refine ⟨Equiv.ofBijective E ⟨hinj, hsur⟩, fun i => ?_, fun i j => ?_⟩
  · show _ = ((MoT.S13T2.decode dec (code w φ c) (E i).1).get (E i).2).2
    rw [hg i]; exact ((hne i.1 i.2).2 i.2).symm
  · show _ ↔ ((MoT.S13T2.decode dec (code w φ c) (E i).1).get (E i).2).1 < ((MoT.S13T2.decode dec (code w φ c) (E j).1).get (E j).2).1
    rw [hg i, hg j, ← lab_get c i.2, ← lab_get c j.2, h.start_lt_iff i.2 j.2]
    exact (ENNReal.toReal_lt_toReal (h.fin i.1 i.2).ne (h.fin j.1 j.2).ne).symm
end Read

end MoT.S13T2
