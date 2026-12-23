import IGBlueprint.Lib.N39_3FinRead
import IGBlueprint.Lib.N21_1ParamWord

/-!
# Node 39.3: the test off the obstacle

`testStep : TestStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin

/-- Readings which are `a` or nothing, with one `a` among the first. -/
theorem pick_of {Y : ℕ → Option Fork} {n : ℕ} {a : Fork} (h : ∀ i, Y i = some a ∨ Y i = none) (hn : Y n = some a) :
    pick (fun i => if i ≤ n then Y i else none) = some a := by
  have h1 : ∃ i, (if i ≤ n then Y i else none) ≠ none := ⟨n, by simp [hn]⟩
  have h2 := Nat.sInf_mem (s := {i | (if i ≤ n then Y i else none) ≠ none}) h1
  unfold pick
  rw [ite_eq_left h1]
  set i := sInf {i | (if i ≤ n then Y i else none) ≠ none}
  have h3 : (if i ≤ n then Y i else none) ≠ none := h2
  show (if i ≤ n then Y i else none) = some a
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi] at h3 ⊢
    exact (h i).resolve_right h3
  · exact absurd (ite_eq_right hi) h3

theorem testStep : TestStep := by
  intro θ d hd z hz E hE n
  obtain ⟨Ω, _, P, h, γ, hO⟩ := exists_rays hd hz
  have hl := law_of hd hO
  set W := win (points d.V.base \ E) with hWd
  have hW : W ≤ d.V.base := fun x hx => by
    have h1 : x ∈ points W := hx
    rw [win_sdiff _ hE.isClosed] at h1; exact h1.1
  have hm : ∀ i, Measurable fun h : Fld d.A.base =>
      d.observe (z, ⟨AnnularTrial.buffered W i, restrictField (AnnularTrial.buffered W i) h⟩) := fun i =>
    (measurable_rd hd.2.2.2.2.2.2.1 (((buf_le W i).trans hW).trans (base_le hd))).comp (measurable_const.prodMk measurable_id)
  have ht : Measurable fun h : Fld d.A.base => tst d.observe d.V.base z h :=
    (measurable_tst hd.2.2.2.2.2.2.1 (base_le hd)).comp (measurable_const.prodMk measurable_id)
  have ht' : Measurable fun h : Fld d.A.base => tstn d.observe W n z h :=
    measurable_tstn hd.2.2.2.2.2.2.1 n (((buf_le W n).trans hW).trans (base_le hd)) z
  let O := points (AnnularTrial.buffered W n)
  have hO' : IsOpen O := (AnnularTrial.buffered W n).isOpen
  let g : Option Fork → Fork := fun o => o.getD default
  have hg : Measurable g := IGBlueprint.Lib.N21_1Pair.measurable_option_getD _
  have hQ : MeasurableSet {h : Fld d.A.base | ∀ a, tst d.observe d.V.base z h = some a → a.union ⊆ O →
      tstn d.observe W n z h = some a} := by
    have e : {h : Fld d.A.base | ∀ a, tst d.observe d.V.base z h = some a → a.union ⊆ O → tstn d.observe W n z h = some a} =
        (fun h => tst d.observe d.V.base z h) ⁻¹' {none} ∪
          ((fun h => g (tst d.observe d.V.base z h)) ⁻¹' {a : Fork | a.union ⊆ O}ᶜ ∪
            (((fun h => tstn d.observe W n z h) ⁻¹' {none})ᶜ ∩
              {h | g (tstn d.observe W n z h) = g (tst d.observe d.V.base z h)})) := by
      ext h
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      generalize tst d.observe d.V.base z h = A
      generalize tstn d.observe W n z h = B
      cases A <;> cases B <;> simp [g] <;> tauto
    rw [e]
    exact (ht meas_none).union (((hg.comp ht) (meas_inside hO').compl).union
      ((ht' meas_none).compl.inter (measurableSet_eq_fun (hg.comp ht') (hg.comp ht))))
  rw [← hl.2]
  refine (ae_map_iff hl.1 hQ).2 ?_
  filter_upwards [ae_tst hd hz hO le_rfl, ae_all_iff.2 fun i => ae_read hd hz hO ((buf_le W i).trans hW)] with x h1 h2 a ha hs
  rw [h1] at ha
  split_ifs at ha with h3
  have ha' := Option.some.inj ha
  subst ha'
  refine pick_of (fun i => ?_) ((h2 n).trans (ite_eq_left ⟨h3.1, hs⟩))
  rw [h2 i]
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

end IGBlueprint.Lib.N39_3Fin
