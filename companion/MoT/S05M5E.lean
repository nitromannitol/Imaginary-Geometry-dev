import MoT.S05M5B
import MoT.S05M5C

/-!
# 5.M5, part E: the record of a chain of surfaces, a Borel function on the quotient

`Psi γ`: the record of a chain of beads, from the normal form `nf` of a bead (part B) and the general record `recd` (part C). On the Borel set `Neat γ n` of chains it is an embedding of the
chain and a record (`psi_spec`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

variable {γ : ℝ} {n : ℕ}

/-- The length of the left bank of a surface, read in the normal form. -/
def ell (γ : ℝ) (b : DBead γ n) : ℝ≥0∞ := bankTotal γ (nf γ b).1 .left

theorem measurable_ell : Measurable (ell γ (n := n)) := (measurable_bank γ .left).comp (measurable_fst.comp measurable_nf)

/-- **The record as a function on the quotient.** -/
def Psi (γ : ℝ) : Chain (DBead γ n) → RawChain (Dec hWin n) := Quotient.lift (recd (ell γ) (nf γ)) fun _ _ h => recd_congr h

theorem measurable_psi : Measurable (Psi γ (n := n)) := fun _ hs => measurable_recd measurable_ell measurable_nf hs

theorem neat_congr {r s : RawChain (DBead γ n)} (h : SameChain r s) (H : (∀ i : Occ r, ob r i ∈ Fine γ) ∧ Tidy (ell γ) r) :
    (∀ i : Occ s, ob s i ∈ Fine γ) ∧ Tidy (ell γ) s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  refine ⟨fun i => ?_, tidy_iso e (fun j => by rw [h1]) h2 H.2⟩
  have := H.1 (e.symm i)
  rwa [h1, e.apply_symm_apply] at this

/-- The chains of good surfaces with positive lengths, finite prefix sums, different labels: a Borel set of the quotient. -/
def Neat (γ : ℝ) (n : ℕ) : Set (Chain (DBead γ n)) :=
  {c | Quotient.lift (fun r : RawChain (DBead γ n) => (∀ i : Occ r, ob r i ∈ Fine γ) ∧ Tidy (ell γ) r)
    (fun _ _ h => propext ⟨neat_congr h, neat_congr (SameChain.symm h)⟩) c}

theorem measurableSet_neat : MeasurableSet (Neat γ n) := measurableSet_tidy measurable_ell measurableSet_fine

/-- On these chains the record is an embedding of the chain, and it is a record. -/
theorem psi_spec {c : Chain (DBead γ n)} (hc : c ∈ Neat γ n) : beads γ (Psi γ c) = c ∧ Anc.IsRecord γ (forget (Psi γ c)) := by
  induction c using Quotient.ind with
  | _ r =>
    obtain ⟨hB, H⟩ : (∀ i : Occ r, ob r i ∈ Fine γ) ∧ Tidy (ell γ) r := hc
    show beads γ (recd (ell γ) (nf γ) r) = Chain.mk r ∧ Anc.IsRecord γ (forget (recd (ell γ) (nf γ) r))
    have h0 := exists_recd_iso (N := nf γ) H
    generalize recd (ell γ) (nf γ) r = t at h0 ⊢
    obtain ⟨e, he⟩ := h0
    have hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab t (e i) < lab t (e j) := fun i j => by
      rw [(he i).2.1, (he j).2.1, ENNReal.toReal_lt_toReal (H.fin i).ne (H.fin j).ne, pre_lt_iff H]
    constructor
    · refine Quotient.sound (SameChain.symm (sameChain_of_iso (e.trans (occMap _ t)) (fun i => ?_) fun i j => ?_))
      · rw [Equiv.trans_apply, ob_map, (he i).1, mk_nf (hB i)]
      · rw [hlt i j, Equiv.trans_apply, Equiv.trans_apply]
        exact (lab_map (DBead.mk γ) t (e i)).symm ▸ (lab_map (DBead.mk γ) t (e j)).symm ▸ Iff.rfl
    · let f : Occ r ≃ Occ (forget t) := e.trans (occMap Prod.fst t)
      have f1 : ∀ i, ob (forget t) (f i) = (nf γ (ob r i)).1 := fun i => by
        rw [← (he i).1]; exact ob_map Prod.fst t (e i)
      have f2 : ∀ i, lab (forget t) (f i) = (pre (ell γ) r i).toReal := fun i => by
        rw [← (he i).2.1]; exact lab_map Prod.fst t (e i)
      have fL : ∀ i, ell γ (ob r i) = (fun h => bankTotal γ h .left) (ob (forget t) (f i)) := fun i => by rw [f1]; rfl
      have flt : ∀ i j : Occ r, lab r i < lab r j ↔ lab (forget t) (f i) < lab (forget t) (f j) := fun i j => by
        rw [f2, f2, ENNReal.toReal_lt_toReal (H.fin i).ne (H.fin j).ne, pre_lt_iff H]
      intro m hm
      obtain ⟨i, hi⟩ := f.surjective ⟨m, hm⟩
      have e1 : m = (f i : ℕ) := (congrArg Subtype.val hi).symm
      have e2 : (f i : ℕ) = e i := rfl
      subst e1
      refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_⟩
      · rw [fieldAt_occ, f1]; exact (hB i).2
      · rw [prefixLen_eq, ← pre_iso f fL flt i, f2, ENNReal.ofReal_toReal (H.fin i).ne]
      · rw [f2]; exact ENNReal.toReal_nonneg
      · rw [holds_iff, ← hit_iso f fL flt i]; exact (he i).2.2.2.1
      · rw [holds_iff, ← hit_iso f fL flt i]; exact (he i).2.2.2.2 k hk

end MoT.S05M5
