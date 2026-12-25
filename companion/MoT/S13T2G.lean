import MoT.S13T2A
import MoT.Sk13Def

/-!
# 13.T2, part G: the lengths of the beads on the concatenated chord (text 18-cyclic 186 to 202)

Deterministic. `null_gaps`: the intervals of a sum of positive jumps without drift, whose partial sums are finite and whose total is infinite, leave a null set.
`thinSeam_of`: clause 2 of 13.3, if the ambient chain and the chain of the pieces on the left are thin, and every bead has a piece on the left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

open MoT.Anc MoT.Sk13

/-! ## Sums without drift -/

section Gaps
variable {X : Type} {w : X → ℝ≥0∞} {S : Set X} {c : RawChain X}

theorem lenIoo_eq {a l : ℝ≥0∞} (ha : a ≠ ⊤) (hl : l ≠ ⊤) : lenIoo a l = Ioo a.toReal (a + l).toReal := by
  have h : a + l ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha, hl⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : 0 < x := ENNReal.ofReal_pos.1 (zero_le.trans_lt h1)
    exact ⟨(ENNReal.lt_ofReal_iff_toReal_lt ha).1 h1, (ENNReal.ofReal_lt_iff_lt_toReal h0.le h).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(ENNReal.lt_ofReal_iff_toReal_lt ha).2 h1, (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans h1.le) h).2 h2⟩

theorem Good.disjoint (h : Good w S c) {i j : ℕ} (hi : (c i).isSome) (hj : (c j).isSome) (hij : i ≠ j) :
    Disjoint (lenIoo (start w c i) (at0 w c i)) (lenIoo (start w c j) (at0 w c j)) :=
  Set.disjoint_left.2 fun _ h1 h2 => hij (h.hit_unique ⟨hi, h1⟩ ⟨hj, h2⟩)

/-- Below the start of a bead the gaps are null. -/
theorem Good.null_below (h : Good w S c) (hw : ∀ i, (c i).isSome → at0 w c i < ⊤) {i : ℕ} (hi : (c i).isSome) :
    volume (Ioc 0 (start w c i).toReal \ ⋃ j ∈ {j | (c j).isSome}, lenIoo (start w c j) (at0 w c j)) = 0 := by
  let B : Set ℕ := {j | (c j).isSome ∧ lab c j < lab c i}
  let U : Set ℝ := ⋃ j ∈ B, lenIoo (start w c j) (at0 w c j)
  have e : ∀ j ∈ B, lenIoo (start w c j) (at0 w c j) = Ioo (start w c j).toReal (start w c j + at0 w c j).toReal := fun j hj =>
    lenIoo_eq (h.fin j hj.1).ne (hw j hj.1).ne
  have hUm : MeasurableSet U := MeasurableSet.biUnion (to_countable B) fun j hj => by rw [e j hj]; exact measurableSet_Ioo
  have hUs : U ⊆ Ioc 0 (start w c i).toReal := iUnion₂_subset fun j hj => by
    rw [e j hj]
    exact fun x hx => ⟨ENNReal.toReal_nonneg.trans_lt hx.1, hx.2.le.trans (ENNReal.toReal_mono (h.fin i hi).ne (start_add_le hj.1 hj.2))⟩
  have hU : volume U = start w c i := by
    rw [measure_biUnion (to_countable B) (fun j hj k hk hjk => h.disjoint hj.1 hk.1 hjk) fun j hj => by rw [e j hj]; exact measurableSet_Ioo]
    rw [tsum_subtype B fun j => volume (lenIoo (start w c j) (at0 w c j))]
    refine tsum_congr (g := fun j => if (c j).isSome ∧ lab c j < lab c i then at0 w c j else 0) fun j => ?_
    by_cases hj : j ∈ B
    · rw [indicator_of_mem hj, ite_eq_left (show (c j).isSome ∧ lab c j < lab c i from hj), e j hj, Real.volume_Ioo, ENNReal.toReal_add (h.fin j hj.1).ne (hw j hj.1).ne, add_sub_cancel_left,
        ENNReal.ofReal_toReal (hw j hj.1).ne]
    · rw [indicator_of_notMem hj, ite_eq_right (show ¬ ((c j).isSome ∧ lab c j < lab c i) from hj)]
  have hd : volume (Ioc 0 (start w c i).toReal \ U) = 0 := by
    rw [measure_sdiff hUs hUm.nullMeasurableSet (by rw [hU]; exact (h.fin i hi).ne), hU, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_toReal (h.fin i hi).ne, tsub_self]
  exact measure_mono_null (sdiff_subset_sdiff_right (biUnion_mono (fun j hj => hj.1) fun _ _ => Subset.rfl)) hd

/-- **A sum without drift**: the intervals of the beads leave a null set. -/
theorem Good.null_gaps (h : Good w S c) (hw : ∀ i, (c i).isSome → at0 w c i < ⊤) (hn : ∀ i, (c i).isSome → ∃ j, (c j).isSome ∧ lab c i < lab c j)
    (ht : ∑' i, at0 w c i = ⊤) : volume (Ioi 0 \ ⋃ j ∈ {j | (c j).isSome}, lenIoo (start w c j) (at0 w c j)) = 0 := by
  have h0 : ∀ i, ¬ (c i).isSome → at0 w c i = 0 := fun i hi => by unfold at0; rw [Option.not_isSome_iff_eq_none.1 hi]; rfl
  have key : ∀ x : ℝ, ∃ i, (c i).isSome ∧ ENNReal.ofReal x ≤ start w c i := by
    intro x
    by_contra hc
    push Not at hc
    refine absurd ht (ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := x))))
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rcases (F.filter fun i => (c i).isSome).eq_empty_or_nonempty with hF | hF
    · rw [Finset.sum_eq_zero fun i hi => h0 i fun hs => by
        have : i ∈ F.filter fun i => (c i).isSome := Finset.mem_filter.2 ⟨hi, hs⟩
        rw [hF] at this; exact absurd this (Finset.notMem_empty i)]
      exact zero_le
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image _ (lab c) hF
      obtain ⟨j, hj, hij⟩ := hn i (Finset.mem_filter.1 hi).2
      refine le_trans ?_ (hc j hj).le
      refine (Finset.sum_le_sum fun k hk => ?_).trans (ENNReal.sum_le_tsum F)
      by_cases hs : (c k).isSome
      · rw [ite_eq_left ⟨hs, (hm k (Finset.mem_filter.2 ⟨hk, hs⟩)).trans_lt hij⟩]
      · rw [h0 k hs]; exact zero_le
  refine measure_mono_null (t := ⋃ i, ⋃ _ : (c i).isSome, Ioc 0 (start w c i).toReal \ ⋃ j ∈ {j | (c j).isSome}, lenIoo (start w c j) (at0 w c j)) ?_ ?_
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi, hxi⟩ := key x
    exact mem_iUnion₂.2 ⟨i, hi, ⟨hx, (ENNReal.ofReal_le_iff_le_toReal (h.fin i hi).ne).1 hxi⟩, hx'⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null fun hi => h.null_below hw hi

end Gaps

/-! ## The seam -/

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData}

theorem forget_some (r : RawChain (Dec hWin 1)) (i : ℕ) : (forget r i).isSome = (r i).isSome := by simp [forget, RawChain.map]

theorem forget_lab (r : RawChain (Dec hWin 1)) (i : ℕ) : lab (forget r) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

/-- The beads with the lengths of the chord in them. -/
def seamChain (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : RawChain ℝ≥0∞ := fun i => (r i).map fun p => (p.1, seamLen γ d i)

theorem seam_some (i : ℕ) : (seamChain γ r d i).isSome = (r i).isSome := by simp [seamChain]

theorem seam_lab (i : ℕ) : lab (seamChain γ r d) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

theorem seam_at0 {i : ℕ} (hi : (r i).isSome) : at0 id (seamChain γ r d) i = seamLen γ d i := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hi
  unfold at0 seamChain; rw [hp]; rfl

theorem seam_start (i : ℕ) : start id (seamChain γ r d) i = seamStart γ r d i := by
  refine tsum_congr fun j => ?_
  rw [seam_some, seam_lab, seam_lab]
  by_cases h : (r j).isSome ∧ lab r j < lab r i
  · rw [ite_eq_left h, ite_eq_left h, seam_at0 h.1]
  · rw [ite_eq_right h, ite_eq_right h]

theorem ite_inst {P : Prop} (i₁ i₂ : Decidable P) (x y : ℝ≥0∞) : @ite _ P i₁ x y = @ite _ P i₂ x y := by congr

/-- Lengths added over the beads of `J` are lengths added over the pieces in these beads. -/
theorem regroup (γ : ℝ) (d : Side → CutData) (J : ℕ → Prop) : (∑' i, if J i then seamLen γ d i else 0) =
    ∑' m, if ((d .left).out m).isSome ∧ J ((d .left).idx m) then bankTotal γ (fieldAt (d .left).out m) .right else 0 := by
  have e : ∀ i, (if J i then seamLen γ d i else 0) = ∑' m, if (d .left).idx m = i then
      (if ((d .left).out m).isSome ∧ J ((d .left).idx m) then bankTotal γ (fieldAt (d .left).out m) .right else 0) else 0 := by
    intro i
    by_cases hi : J i
    · rw [ite_eq_left hi]
      refine tsum_congr fun m => ?_
      by_cases h1 : (d .left).idx m = i
      · simp only [h1, and_true, hi, ite_true]
      · simp only [h1, and_false, ite_false]
    · rw [ite_eq_right hi]
      refine (ENNReal.tsum_eq_zero.2 fun m => ?_).symm
      by_cases h1 : (d .left).idx m = i
      · simp only [h1, hi, and_false, ite_false, ite_self]
      · simp only [h1, ite_false]
  rw [tsum_congr e, ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  refine (tsum_congr fun i => ?_).trans (tsum_ite_eq ((d .left).idx m) fun _ =>
    if ((d .left).out m).isSome ∧ J ((d .left).idx m) then bankTotal γ (fieldAt (d .left).out m) .right else 0)
  by_cases h : (d .left).idx m = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- A thin chain has no last bead. -/
theorem thin_next {q : RawChain HField} (h : ThinChain γ q) {i : ℕ} (hi : (q i).isSome) : ∃ j, (q j).isSome ∧ lab q i < lab q j := by
  by_contra hc
  push Not at hc
  refine absurd (h.total .left) (ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨h.prefix_length i .left hi, (h.length i .left hi).2⟩)))
  have e : bankTotal γ (fieldAt q i) .left = ∑' k, if k = i then bankTotal γ (fieldAt q i) .left else 0 := (tsum_ite_eq i fun _ => _).symm
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : (q k).isSome
  · rcases (hc k hk).lt_or_eq with h1 | h1
    · rw [ite_eq_left hk, ite_eq_left ⟨hk, h1⟩]; exact le_self_add
    · obtain rfl := h.labels k i hk hi h1
      rw [ite_eq_left hk, ite_eq_left rfl]; exact le_add_self
  · rw [ite_eq_right hk]; exact zero_le

/-- **Clause 2 of 13.3**, from thin chains. -/
theorem thinSeam_of (hd : (d .left).Of γ half (walls 0) r) (hr : ThinChain γ (forget r)) (hA : ThinChain γ (d .left).out)
    (hp : ∀ i, (r i).isSome → ∃ m, ((d .left).out m).isSome ∧ (d .left).idx m = i) : ThinSeam γ r d := by
  have hidx : ∀ m, ((d .left).out m).isSome → (r ((d .left).idx m)).isSome := fun m hm => by
    obtain ⟨⟨l', g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h, c, e', -⟩ := hd.1 m l' g e
    rw [e']; rfl
  have hnext : ∀ i, (r i).isSome → ∃ j, (r j).isSome ∧ lab r i < lab r j := fun i hi => by
    obtain ⟨j, h1, h2⟩ := thin_next hr (i := i) (by rwa [forget_some])
    exact ⟨j, by rwa [forget_some] at h1, by rwa [forget_lab, forget_lab] at h2⟩
  have hpos : ∀ i, (r i).isSome → 0 < seamLen γ d i := fun i hi => by
    obtain ⟨m, hm, rfl⟩ := hp i hi
    refine (hA.length m .right hm).1.trans_le (le_trans ?_ (ENNReal.le_tsum m))
    rw [ite_eq_left ⟨hm, rfl⟩]
  have hstart : ∀ i, (r i).isSome → seamStart γ r d i < ⊤ := fun i hi => by
    obtain ⟨m, hm, rfl⟩ := hp i hi
    refine lt_of_eq_of_lt ((tsum_congr fun j => ite_inst _ _ _ _).trans (regroup γ d fun j => (r j).isSome ∧ lab r j < lab r ((d .left).idx m))) ?_
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) (hA.prefix_length m .right hm)
    by_cases hk : ((d .left).out k).isSome ∧ (r ((d .left).idx k)).isSome ∧ lab r ((d .left).idx k) < lab r ((d .left).idx m)
    · rw [ite_eq_left hk, ite_eq_left ⟨hk.1, (hd.2.2.2 k m hk.1 hm).2 (Or.inl hk.2.2)⟩]
    · rw [ite_eq_right hk]; exact zero_le
  have hle : ∀ i j, (r i).isSome → lab r i < lab r j → seamStart γ r d i + seamLen γ d i ≤ seamStart γ r d j := fun i j hi hij => by
    have := start_add_le (w := id) (c := seamChain γ r d) (i := i) (j := j) (by rwa [seam_some]) (by rwa [seam_lab, seam_lab])
    rwa [seam_start, seam_start, seam_at0 hi] at this
  have hlen : ∀ i, (r i).isSome → seamLen γ d i < ⊤ := fun i hi => by
    obtain ⟨j, hj, hij⟩ := hnext i hi
    exact (le_add_self.trans (hle i j hi hij)).trans_lt (hstart j hj)
  have htot : (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ := by
    refine ((tsum_congr fun j => ite_inst _ _ _ _).trans (regroup γ d fun i => (r i).isSome)).trans ?_
    rw [← hA.total .right]
    refine tsum_congr fun m => ?_
    by_cases hm : ((d .left).out m).isSome
    · rw [ite_eq_left hm, ite_eq_left ⟨hm, hidx m hm⟩]
    · rw [ite_eq_right hm, ite_eq_right fun h => hm h.1]
  have hG : Good id univ (seamChain γ r d) := by
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_, fun i hi => ?_, fun _ _ _ => trivial⟩
    · rw [seam_some] at hi hj; rw [seam_lab, seam_lab] at hij
      exact hr.labels i j (by rwa [forget_some]) (by rwa [forget_some]) (by rwa [forget_lab, forget_lab])
    · rw [seam_some] at hi; rw [seam_at0 hi]; exact hpos i hi
    · rw [seam_some] at hi; rw [seam_start]; exact hstart i hi
  have hint : ∀ i, (r i).isSome → beadInterval γ r d i = lenIoo (start id (seamChain γ r d) i) (at0 id (seamChain γ r d) i) := fun i hi => by
    rw [seam_start, seam_at0 hi]; rfl
  refine ⟨fun i hi => ⟨hpos i hi, hlen i hi, hstart i hi⟩, htot, fun i j hi hj hij => ?_, ?_⟩
  · rw [hint i hi, hint j hj]
    exact hG.disjoint (by rwa [seam_some]) (by rwa [seam_some]) hij
  · have h1 := hG.null_gaps (fun i hi => by rw [seam_some] at hi; rw [seam_at0 hi]; exact hlen i hi) (fun i hi => by
      rw [seam_some] at hi
      obtain ⟨j, hj, hij⟩ := hnext i hi
      exact ⟨j, by rwa [seam_some], by rwa [seam_lab, seam_lab]⟩) (by
      rw [← htot]
      refine tsum_congr fun i => ?_
      by_cases hi : (r i).isSome
      · rw [ite_eq_left hi, seam_at0 hi]
      · rw [ite_eq_right hi]
        unfold at0 seamChain; rw [Option.not_isSome_iff_eq_none.1 hi]; rfl)
    have e : (⋃ i ∈ {i | (r i).isSome}, beadInterval γ r d i) =
        ⋃ j ∈ {j | (seamChain γ r d j).isSome}, lenIoo (start id (seamChain γ r d) j) (at0 id (seamChain γ r d) j) := by
      simp only [seam_some]
      exact iUnion₂_congr hint
    rwa [← e] at h1

end MoT.S13T2
