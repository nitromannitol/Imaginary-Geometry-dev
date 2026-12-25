import MoT.S04C2EA
import MoT.S04C2EF
import MoT.S04C2EG
import MoT.S04J0C

/-!
# The pinches of the thin wedge (piece 4.C2e, text 06-levels 384-393) and the lists of a Poisson chain (piece 4.C2f)

It is deterministic on the event of `S04J0.labels_sizes_sums` (4.C2a), used for
the lengths of the two banks. The geometry is in `S04C2EA`. Difference from the text: a pinch is read as the set of the beads before it, so no completion and
no density of the labels is needed.

Part 1 is
`hasLaw_nthIn` (`S04C2EF`), part 2 is `Nice.nthOf_nthIn` (`S04C2EB`), part 3 is `phi_same` (`S04C2EG`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2E

/-- A sum over the entries of a chain as a sum over the type of the entries. -/
theorem tsum_entries {X : Type} (r : RawChain X) (f : ℕ → ℝ≥0∞) (p : ℕ → Prop) :
    (∑' j, if (r j).isSome ∧ p j then f j else 0) = wt (fun j : {j // (r j).isSome} => f j) {j | p j} := by
  unfold wt
  rw [tsum_subtype {j : {j // (r j).isSome} | p j} (fun j => f j)]
  rw [← tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome})]
  · refine tsum_congr fun j => ?_
    have := j.2
    simp only [mem_ofPred_eq] at this
    simp [indicator, this]
  · intro j hj
    by_contra h
    exact hj (ite_eq_right fun h' => h h'.1)

theorem pinch_of (HA : (∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤)) : (∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ s, (∀ i, (r i).isSome → MoT.Anc.endLen γ r s i < ⊤) ∧ volume (MoT.Anc.pinches γ r s) = 0 ∧
        MoT.Anc.pinches γ r s = closure ({0} ∪ ⋃ i ∈ {i | (r i).isSome}, {(MoT.Anc.prefixLen γ r s i).toReal, (MoT.Anc.endLen γ r s i).toReal})) ∧
      ∃! e : MoT.Anc.pinches γ r .left ≃o MoT.Anc.pinches γ r .right, ∀ (x : MoT.Anc.pinches γ r .left) (i : ℕ), (r i).isSome →
        ((x : ℝ) = (MoT.Anc.prefixLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.prefixLen γ r .right i).toReal) ∧
        ((x : ℝ) = (MoT.Anc.endLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.endLen γ r .right i).toReal)) := by
  intro γ w hγ hw hw'
  filter_upwards [HA hγ hw hw'] with r hr
  obtain ⟨h1, h2, -, h4⟩ := hr
  let ι := {j // (r j).isSome}
  let l : ι → ℝ := fun j => lab r j
  let b : Side → ι → ℝ≥0∞ := fun s j => bankTotal γ (fieldAt r j) s
  have hl : Function.Injective l := fun i j h => Subtype.ext (h2 i j i.2 j.2 h)
  have hbeg : ∀ s (i : ι), Anc.prefixLen γ r s i = beg l (b s) i := fun s i => tsum_entries r _ _
  have hfin : ∀ s (i : ι), Anc.endLen γ r s i = fin l (b s) i := fun s i => by
    rw [fin_eq hl, ← hbeg]; rfl
  have H : ∀ s, Good l (b s) := fun s =>
    { inj := hl
      pos := fun i => ((h1 i i.2).2 (.len s)).1
      lt_top := fun i => by
        have := (h4 (.len s)).1 (lab r i)
        rw [tsum_entries r] at this
        exact this
      top := by
        have h := (h4 (.len s)).2
        have h' := tsum_entries r (fun i => bankTotal γ (fieldAt r i) s) fun _ => True
        simp only [and_true] at h'
        exact h'.symm.trans h }
  have hrest : ∀ s, Anc.pinches γ r s = rest l (b s) := fun s => by
    ext x
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i hi => ?_⟩
    · rw [← hbeg, ← hfin]; exact h i i.2
    · have := h ⟨i, hi⟩
      rwa [← hbeg, ← hfin] at this
  refine ⟨fun s => ⟨fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · rw [hfin s ⟨i, hi⟩]; exact (H s).lt_top _
  · rw [hrest]; exact (H s).volume_rest
  · rw [hrest, (H s).rest_eq_closure]
    congr 2
    ext x
    simp only [mem_iUnion, ← hbeg, ← hfin]
    exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  · rw [hrest, hrest]
    refine (existsUnique_congr fun e => ?_).1 (existsUnique_iso (H .left) (H .right))
    refine forall_congr' fun x => ⟨fun h i hi => ?_, fun h i => ?_⟩
    · rw [hbeg _ ⟨i, hi⟩, hbeg _ ⟨i, hi⟩, hfin _ ⟨i, hi⟩, hfin _ ⟨i, hi⟩]; exact h ⟨i, hi⟩
    · have := h i i.2
      rwa [hbeg, hbeg, hfin, hfin] at this

/-- **4.C2e, the pinches.** Almost surely, on each bank: every bead ends at a finite distance, the complement of the open bead sides is null and is the closure
of the end points together with zero; and exactly one order isomorphism of the two complements carries the two ends of each bead to the two ends of
the same bead. -/
theorem pinch : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ s, (∀ i, (r i).isSome → MoT.Anc.endLen γ r s i < ⊤) ∧ volume (MoT.Anc.pinches γ r s) = 0 ∧
        MoT.Anc.pinches γ r s = closure ({0} ∪ ⋃ i ∈ {i | (r i).isSome}, {(MoT.Anc.prefixLen γ r s i).toReal, (MoT.Anc.endLen γ r s i).toReal})) ∧
      ∃! e : MoT.Anc.pinches γ r .left ≃o MoT.Anc.pinches γ r .right, ∀ (x : MoT.Anc.pinches γ r .left) (i : ℕ), (r i).isSome →
        ((x : ℝ) = (MoT.Anc.prefixLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.prefixLen γ r .right i).toReal) ∧
        ((x : ℝ) = (MoT.Anc.endLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.endLen γ r .right i).toReal) := pinch_of @MoT.S04J0.labels_sizes_sums

/-- **4.C2f, the lists.** `ν` is a measure on fields, `A 0 ⊆ A 1 ⊆ …` have positive finite measure, their union has full measure, and `∑ 1/ν(A n) < ∞`. For the Poisson
collection of intensity `ds ⊗ ν`: the marks in `A n`, listed in the order of the labels, are independent with the law `ν( · | A n)`; the list for `n` is a
sublist of the list for `n+1`; and one Borel map gives back the collection, labels included, from all lists. -/
theorem lists : ∀ {ν : Measure HField} [SigmaFinite ν] {A : ℕ → Set HField} (hA : ∀ n, MeasurableSet (A n)) (hm : Monotone A) (h0 : ∀ n, 0 < ν (A n))
    (h1 : ∀ n, ν (A n) < ⊤) (hu : ν (⋃ n, A n)ᶜ = 0) (hs : ∑' n, (ν (A n))⁻¹ < ⊤),
    (∀ n, HasLawOn (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)) (fun r => MoT.Sk04.nthIn r (A n))
      (Measure.infinitePi fun _ : ℕ => (ProbabilityTheory.cond ν (A n)).map Option.some)) ∧
    (∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), ∀ n, MoT.Sk04.nthOf (MoT.Sk04.nthIn r (A (n + 1))) (A n) = MoT.Sk04.nthIn r (A n)) ∧
    ∃ Φ : (ℕ → ℕ → Option HField) → RawChain HField, Measurable Φ ∧
      ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), MoT.Sk04.SamePoints (Φ fun n => MoT.Sk04.nthIn r (A n)) r := by
  intro ν _ A hA hm h0 h1 hu hs
  have hN : ∀ᵐ r ∂poissonSeq (inten ν), ∀ m, Nice r (A m) := ae_all_iff.2 fun m => ae_nice ν (hA m) (h1 m).ne
  refine ⟨fun n => hasLaw_nthIn ν (hA n) (h0 n).ne' (h1 n).ne, ?_, Phi A fun m => (ν (A m)).toReal, measurable_Phi hA _, ?_⟩
  · filter_upwards [hN] with r hr n using (hr (n + 1)).nthOf_nthIn (hm n.le_succ)
  · have hU : ∀ᵐ h ∂ν, h ∈ ⋃ n, A n := hu
    filter_upwards [hN, ae_lab_inj ν, S04J0.ae_mark ν hU, ae_counts ν hA h0 h1 hs] with r h2 h3 h4 h5
    exact phi_same hm (fun m => ENNReal.toReal_pos (h0 m).ne' (h1 m).ne) h2 h3 (fun i hi => h4 i _ _ (some_eq hi)) h5

end MoT.S04C2E
