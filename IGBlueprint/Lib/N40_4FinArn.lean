import IGBlueprint.Lib.N40_4FinDtr
import IGBlueprint.Lib.N40_4FinQAsm

/-!
# Node 40.4: the event of `i` right pieces

`arv_null`: the event that the first `i` own pieces are pieces of the ray is measurable up to null sets. `arv_cut`: the same with all
these changes before a given time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N42_4Fin (Fair ins)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {i j n : ℕ} {T : ℕ → OwnTest} {μ : Measure PlaneField} {h : PlaneField}

theorem arv_succ (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (ht : h ∈ Ev u p l T j → Stp u p l h T j (tim u p l T j h)) :
    Arv u p l T (j + 1) h ↔ (∀ r ∈ Finset.range (j + 1), h ∈ Ev u p l T r) ∧ T j (own u p l h T j).record (nxt u p l h T j) = tim u p l T j h := by
  constructor
  · intro A
    have h1 : ∀ r ∈ Finset.range (j + 1), h ∈ Ev u p l T r := fun r hr =>
      ⟨(Finset.mem_range.1 hr).trans_le A.le, A.rc r (Finset.mem_range.1 hr).le, A.hd r (Finset.mem_range.1 hr)⟩
    exact ⟨h1, stp_val hu hv N hF A (ht (h1 j (Finset.self_mem_range_succ j)))⟩
  · rintro ⟨h1, h2⟩
    have hj := h1 j (Finset.self_mem_range_succ j)
    have h3 := (gap_step hu hv N hF hj.1.le hj.2.1 hj.2.2 (fun _ => ⟨_, ht hj, h2⟩) fun e => absurd hj.1 (by omega)).1 hj.1
    refine ⟨hj.1, fun r hr => ?_, fun r hr => (h1 r (Finset.mem_range.2 hr)).2.2⟩
    rcases Nat.lt_or_eq_of_le hr with a | rfl
    · exact (h1 r (Finset.mem_range.2 a)).2.1
    · exact h3

/-- **The event of `i` right pieces.** -/
theorem arv_null (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) : NullMeasurableSet {h | Arv u p l T i h} μ := by
  cases i with
  | zero => rw [show {h | Arv u p l T 0 h} = univ from eq_univ_of_forall fun _ => arv_zero]; exact MeasurableSet.univ.nullMeasurableSet
  | succ j =>
    have h1 : AEMeasurable (fun h => T j (own u p l h T j).record (nxt u p l h T j)) (μ.restrict (Ev u p l T j)) :=
      (hT j).1.comp_aemeasurable (F.pair hT j)
    have h2 : AEMeasurable (fun h => (tim u p l T j h : ℝ≥0∞)) (μ.restrict (Ev u p l T j)) := (F.time hT j).coe_nnreal_ennreal
    have h3 := nullMeasurableSet_eq_fun h1 h2
    rw [nullMeasurableSet_restrict (F.null hT j)] at h3
    have h4 := (NullMeasurableSet.biInter (Finset.range (j + 1)).countable_toSet fun r _ => F.null hT r).inter h3
    refine h4.congr ?_
    filter_upwards [F.nic, F.bef, F.fair hT, tim_spec F hT j] with h N hb hF ht
    subst hb
    refine propext (Iff.trans ?_ (arv_succ F.plan F.lens N hF ht).symm)
    constructor
    · rintro ⟨a1, a2, -⟩
      exact ⟨fun r hr => mem_iInter₂.1 a1 r hr, a2⟩
    · rintro ⟨a1, a2⟩
      exact ⟨mem_iInter₂.2 a1, a2, a1 j (Finset.self_mem_range_succ j)⟩

theorem cht_aem (F : Fb u p d l μ n) (j : ℕ) : AEMeasurable (fun h => chT u p h j) μ :=
  ((N34_5Fin.meas_opt (f := fun o : Option (ℝ × ℝ) => (o.map Prod.snd).getD 0) (by exact measurable_snd)).comp
    (N30_2Rec.measurable_getElem?' (α := ℝ × ℝ) j)).comp_aemeasurable F.bm.stg

/-- **The event of `i` right pieces before the time `q`.** -/
theorem arv_cut (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) (q : ℝ) :
    NullMeasurableSet {h | Arv u p l T i h ∧ ∀ j < i, chT u p h (n + j) < q} μ := by
  have h1 : NullMeasurableSet (⋂ j ∈ Finset.range i, {h | chT u p h (n + j) < q}) μ :=
    NullMeasurableSet.biInter (Finset.range i).countable_toSet fun j _ => nullMeasurableSet_lt (cht_aem F _) aemeasurable_const
  refine ((arv_null F hT i).inter h1).congr (ae_of_all _ fun h => propext ?_)
  exact and_congr Iff.rfl (mem_iInter₂.trans ⟨fun a j hj => a j (Finset.mem_range.2 hj), fun a j hj => a j (Finset.mem_range.1 hj)⟩)

end IGBlueprint.Lib.N40_4Fin
