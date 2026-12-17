import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.N14_4Stack
import IGBlueprint.Lib.N14_1Kernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- The common-field pair, written in the `Fin 2` indexing of the stack. -/
theorem two_stack_hasLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hB : Bichord k w (N14_1.pairLaw k w)) (hU : ∃! μ, BichordIn f k w μ)
    {μ : Measure (Fin 2 → Curve)} (hμ : OrderedIn f k w μ) :
    HasLawOn ((w.more 0 2).field k) (fun h i => (stackGraph k w h i).map f) μ := by
  let P := (w.more 0 2).field k
  let A := fun h : HField => (N14_1.pathL k w h, N14_1.pathR k w h)
  let B := fun h : HField => fun i : Fin 2 => (stackGraph k w h i).map f
  have hAm : Measurable A := (N14_1.measurable_pathL hk hw).prodMk (N14_1.measurable_pathR hk hw)
  have hP : P.map A = N14_1.pairLaw k w := rfl
  have h1 : AEMeasurable (fun c : Curve => c.map f) ((P.map A).map Prod.fst) := by
    rw [hP, (N14_1.pair_marginals hk hw).1]
    exact N14_1.aemeasurable_map_chordal hk (N14_1.ordered_more' hw 0 2) hf
  have h2 : AEMeasurable (fun c : Curve => c.map f) ((P.map A).map Prod.snd) := by
    rw [hP, (N14_1.pair_marginals hk hw).2]
    exact N14_1.aemeasurable_map_chordal hk (N14_1.ordered_more' hw 2 0) hf
  have hmap : AEMeasurable (mapP f) (P.map A) :=
    (h1.comp_aemeasurable measurable_fst.aemeasurable).prodMk
      (h2.comp_aemeasurable measurable_snd.aemeasurable)
  have he : e2 ∘ B = mapP f ∘ A := by
    funext h
    simp [B, A, mapP, stackGraph, Word.stack, N14_1.pathL, N14_1.pathR,
      N25_2Pin.shift_zero]
  have hμ' : μ.map e2 = (P.map A).map (mapP f) := by
    obtain ⟨ν, -, hunique⟩ := hU
    have hb1 : BichordIn f k w (μ.map e2) := (orderedIn_two_iff f k w μ).1 hμ
    have hb2 : BichordIn f k w ((P.map A).map (mapP f)) := ⟨P.map A, hP.symm ▸ hB, hmap, rfl⟩
    exact (hunique _ hb1).trans (hunique _ hb2).symm
  have hBm' : AEMeasurable (e2 ∘ B) P := by rw [he]; exact hmap.comp_aemeasurable hAm.aemeasurable
  have hBm : AEMeasurable B P := by
    have he' : B = e2.symm ∘ (e2 ∘ B) := funext fun h => (e2.symm_apply_apply _).symm
    rw [he']
    exact e2.symm.measurable.comp_aemeasurable hBm'
  refine ⟨hBm, ?_⟩
  have hpush : (P.map B).map e2 = μ.map e2 := by
    rw [AEMeasurable.map_map_of_aemeasurable e2.measurable.aemeasurable hBm, he, hμ',
      AEMeasurable.map_map_of_aemeasurable hmap hAm.aemeasurable]
  have hback := congrArg (fun ν : Measure (Curve × Curve) => ν.map e2.symm) hpush
  simpa only [MeasurableEquiv.map_symm_map] using hback

/-- Both conclusions of 14.4 for two paths, using the stipulated bichord uniqueness in the chart. -/
theorem two_full_of {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    (hU : ∃! μ, BichordIn f k w μ) :
    (∃! μ : Measure (Fin 2 → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin 2 → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2 * (2 - 1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin 2, PathOf k (w.stack i) P (fun h => shift h (-2 * i.val * lam k))
        (fun h => stackGraph k w h i)) := by
  refine ⟨two_of hU, fun h4 μ hμ => ?_⟩
  refine ⟨?_, fun i => pathOf_stack hk.1 hw.1 i⟩
  simpa only [show (2 : ℝ) * (2 - 1 : ℕ) = 2 by norm_num] using
    two_stack_hasLaw hk.1 hw.1 hf.1.1.2 (N14_1.pairLaw_bichord hk hw
      (fun h => (h4.ne h).elim)) hU hμ

end IGBlueprint.Lib.N14_4
