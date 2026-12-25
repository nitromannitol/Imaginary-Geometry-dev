import MoT.SrfCut
import MoT.SrfGroup

/-!
# Section 15: records of a chain, the deterministic part

`beadLen`: the length of a bank, as a function of the bead; `Chain.trunc`: keep the objects whose prefix is below a level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

/-! ## Records of a chain (D15.R) -/

section Trunc

variable {X : Type}

/-- The size of the entry `j`, `0` if there is none. -/
def entry (f : X → ℝ≥0∞) (r : RawChain X) (j : ℕ) : ℝ≥0∞ := ((r j).map fun p => f p.2).getD 0

/-- The sum of the sizes `f` of all earlier objects. -/
def rawPre (f : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n then entry f r j else 0

/-- Keep the objects whose prefix is below `L`. An object which crosses `L` is kept in full. -/
def rawTrunc (f : X → ℝ≥0∞) (L : ℝ≥0∞) (r : RawChain X) : RawChain X := fun n => if rawPre f r n < L then r n else none

theorem rawTrunc_some {f : X → ℝ≥0∞} {L : ℝ≥0∞} {r : RawChain X} {n : ℕ} :
    (rawTrunc f L r n).isSome ↔ (r n).isSome ∧ rawPre f r n < L := by
  unfold rawTrunc; split_ifs with h <;> simp [h]

theorem rawTrunc_eq {f : X → ℝ≥0∞} {L : ℝ≥0∞} {r : RawChain X} {n : ℕ} (h : rawPre f r n < L) : rawTrunc f L r n = r n := by
  simp [rawTrunc, h]

theorem lab_eq {r : RawChain X} {n : ℕ} (h : (r n).isSome) : lab r n = ((r n).get h).1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [lab, hp]

theorem entry_eq (f : X → ℝ≥0∞) {r : RawChain X} {n : ℕ} (h : (r n).isSome) : entry f r n = f ((r n).get h).2 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [entry, hp]

theorem rawPre_mono (f : X → ℝ≥0∞) (r : RawChain X) {n m : ℕ} (h : lab r n ≤ lab r m) : rawPre f r n ≤ rawPre f r m := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : (r j).isSome ∧ lab r j < lab r n
  · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.trans_le h⟩]
  · rw [ite_eq_right hj]; exact zero_le

/-- A sum over the occupied entries. -/
theorem rawPre_sub (f : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) :
    rawPre f r n = ∑' j : {j // (r j).isSome}, if lab r j.1 < lab r n then entry f r j.1 else 0 := by
  unfold rawPre
  rw [← tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome})]
  · refine tsum_congr fun j => ?_
    have hj : (r j.1).isSome := j.2
    simp [hj]
  · intro j hj
    by_contra h
    exact hj (ite_eq_right fun h' => h h'.1)

theorem rawPre_same (f : X → ℝ≥0∞) {r s : RawChain X} (e : {n // (r n).isSome} ≃ {n // (s n).isSome})
    (h1 : ∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2)
    (h2 : ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔
      ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1) (n : {n // (r n).isSome}) :
    rawPre f r n.1 = rawPre f s (e n).1 := by
  rw [rawPre_sub, rawPre_sub, ← e.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [entry_eq f j.2, entry_eq f (e j).2, h1 j, lab_eq j.2, lab_eq n.2, lab_eq (e j).2, lab_eq (e n).2]
  simp only [h2 j n]

theorem rawTrunc_same (f : X → ℝ≥0∞) (L : ℝ≥0∞) {r s : RawChain X} (h : SameChain r s) :
    SameChain (rawTrunc f L r) (rawTrunc f L s) := by
  obtain ⟨e, h1, h2⟩ := h
  have hp := rawPre_same f e h1 h2
  let g : {n // (rawTrunc f L r n).isSome} ≃ {n // (rawTrunc f L s n).isSome} :=
    { toFun := fun n => ⟨(e ⟨n.1, (rawTrunc_some.1 n.2).1⟩).1, rawTrunc_some.2 ⟨(e ⟨n.1, _⟩).2, hp ⟨n.1, _⟩ ▸ (rawTrunc_some.1 n.2).2⟩⟩
      invFun := fun n => ⟨(e.symm ⟨n.1, (rawTrunc_some.1 n.2).1⟩).1, rawTrunc_some.2 ⟨(e.symm ⟨n.1, _⟩).2, by
        rw [hp]; simpa using (rawTrunc_some.1 n.2).2⟩⟩
      left_inv := fun n => by simp
      right_inv := fun n => by simp }
  have hr : ∀ n : {n // (rawTrunc f L r n).isSome}, (rawTrunc f L r n.1).get n.2 = (r n.1).get (rawTrunc_some.1 n.2).1 := fun n => by
    simp only [rawTrunc_eq (rawTrunc_some.1 n.2).2]
  have hs : ∀ n : {n // (rawTrunc f L s n).isSome}, (rawTrunc f L s n.1).get n.2 = (s n.1).get (rawTrunc_some.1 n.2).1 := fun n => by
    simp only [rawTrunc_eq (rawTrunc_some.1 n.2).2]
  refine ⟨g, fun n => ?_, fun n m => ?_⟩
  · rw [hr, hs]; exact h1 ⟨n.1, _⟩
  · rw [hr, hr, hs, hs]; exact h2 ⟨n.1, _⟩ ⟨m.1, _⟩

/-- The same on ordered chains. -/
def Chain.trunc (f : X → ℝ≥0∞) (L : ℝ≥0∞) : Chain X → Chain X :=
  Quotient.map (rawTrunc f L) fun _ _ h => rawTrunc_same f L h

theorem Chain.trunc_mk (f : X → ℝ≥0∞) (L : ℝ≥0∞) (r : RawChain X) : Chain.trunc f L (Chain.mk r) = Chain.mk (rawTrunc f L r) := rfl

/-- A smaller record is read from a larger one. -/
theorem rawTrunc_trunc (f : X → ℝ≥0∞) {L M : ℝ≥0∞} (h : L ≤ M) (r : RawChain X) : rawTrunc f L (rawTrunc f M r) = rawTrunc f L r := by
  have key : ∀ n, rawPre f r n < M → rawPre f (rawTrunc f M r) n = rawPre f r n := fun n hn => by
    have hl : lab (rawTrunc f M r) n = lab r n := by simp [lab, rawTrunc_eq hn]
    refine tsum_congr fun j => ?_
    by_cases hj : rawPre f r j < M
    · have : lab (rawTrunc f M r) j = lab r j := by simp [lab, rawTrunc_eq hj]
      simp only [this, hl, entry, rawTrunc_eq hj]
    · have h1 : ¬ ((r j).isSome ∧ lab r j < lab r n) := fun h' => hj ((rawPre_mono f r h'.2.le).trans_lt hn)
      have h2 : ¬ (rawTrunc f M r j).isSome := fun h' => hj (rawTrunc_some.1 h').2
      rw [ite_eq_right h1, ite_eq_right fun h' => h2 h'.1]
  funext n
  by_cases hn : rawPre f r n < M
  · simp only [rawTrunc, key n hn, hn, ite_true]
  · have h1 : rawTrunc f M r n = none := by simp [rawTrunc, hn]
    have h2 : ¬ rawPre f r n < L := fun h' => hn (h'.trans_le h)
    show (if _ then rawTrunc f M r n else none) = if rawPre f r n < L then r n else none
    rw [h1, ite_eq_right h2, ite_self]

theorem Chain.trunc_trunc (f : X → ℝ≥0∞) {L M : ℝ≥0∞} (h : L ≤ M) (C : Chain X) :
    Chain.trunc f L (Chain.trunc f M C) = Chain.trunc f L C := by
  induction C using Quotient.inductionOn with
  | h r => exact congrArg Chain.mk (rawTrunc_trunc f h r)

end Trunc

/-- The length of the bank `s` in almost all dilated charts at once. -/
def essLen (γ : ℝ) (s : Side) (h : HField) : ℝ≥0∞ :=
  essSup (fun a : ℝ => bankTotal γ (chg γ hWin (mulChart a) h) s) (volume.restrict (Ioi 0))

theorem essSup_scale (f : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 < b) :
    essSup (fun a => f (b * a)) (volume.restrict (Ioi (0 : ℝ))) = essSup f (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : (volume.restrict (Ioi (0 : ℝ))).map (fun a => b * a) = ENNReal.ofReal |b⁻¹| • volume.restrict (Ioi (0 : ℝ)) := by
    have h2 : (fun a : ℝ => b * a) ⁻¹' Ioi 0 = Ioi 0 := by ext x; simp [hb]
    have h3 := Measure.restrict_map (μ := (volume : Measure ℝ)) (measurable_const_mul b) (measurableSet_Ioi (a := (0 : ℝ)))
    rw [h2, Real.map_volume_mul_left hb.ne', Measure.restrict_smul] at h3
    exact h3.symm
  have h4 := (Homeomorph.mulLeft₀ b hb.ne').measurableEmbedding.essSup_map_measure (g := f) (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [show (⇑(Homeomorph.mulLeft₀ b hb.ne') : ℝ → ℝ) = fun a => b * a from rfl, h1] at h4
  rw [show (fun a => f (b * a)) = f ∘ fun a => b * a from rfl, ← h4]
  have h5 : ENNReal.ofReal |b⁻¹| ≠ 0 := by simp [hb.ne']
  exact le_antisymm (essSup_mono_measure Measure.smul_absolutelyContinuous) (essSup_mono_measure (Measure.absolutelyContinuous_smul h5))

theorem essLen_dil (γ : ℝ) (s : Side) (h : HField) {b : ℝ} (hb : 0 < b) :
    essLen γ s (chg γ hWin (mulChart (b : ℂ)) h) = essLen γ s h := by
  have h1 : ∀ a ∈ Ioi (0 : ℝ), bankTotal γ (chg γ hWin (mulChart (a : ℂ)) (chg γ hWin (mulChart (b : ℂ)) h)) s =
      bankTotal γ (chg γ hWin (mulChart ((b * a : ℝ) : ℂ)) h) s := fun a ha => by
    have e : mulChart (b : ℂ) ∘ mulChart (a : ℂ) = mulChart ((b * a : ℝ) : ℂ) := by
      funext z
      show (b : ℂ) * (a * z) = ((b * a : ℝ) : ℂ) * z
      push_cast; ring
    rw [chg_comp γ (conf_mul_half hb) (conf_mul_half ha), e]
  have h2 := essSup_scale (fun a : ℝ => bankTotal γ (chg γ hWin (mulChart (a : ℂ)) h) s) hb
  exact (essSup_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h1))).trans h2

/-- **The length of the bank `s` of a bead**, a function of the bead: the essential supremum over the charts. It is a Borel function of the
bead, and it is `bankTotal γ h s` if the length of `h` is the same in all dilated charts. -/
def beadLen (γ : ℝ) (s : Side) : Bead γ → ℝ≥0∞ :=
  Quot.lift (fun p => essLen γ s p.1) (by
    rintro p _ ⟨b, hb, rfl⟩
    exact (essLen_dil γ s p.1 hb).symm)

theorem beadLen_of (γ : ℝ) (s : Side) (h : HField) : beadLen γ s (Bead.of γ h) = essLen γ s h := rfl

theorem beadLen_eq {γ : ℝ} {s : Side} {h : HField}
    (hh : ∀ a : ℝ, 0 < a → bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s) :
    beadLen γ s (Bead.of γ h) = bankTotal γ h s := by
  rw [beadLen_of]
  unfold essLen
  rw [essSup_congr_ae (g := fun _ => bankTotal γ h s)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => hh a ha))]
  refine essSup_const _ fun h0 => ?_
  have := congrArg (fun μ : Measure ℝ => μ (Ioi 0)) h0
  simp at this

end MoT.Sk15
