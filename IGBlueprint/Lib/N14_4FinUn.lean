import IGBlueprint.Lib.N14_4FinEx
import IGBlueprint.Lib.N14_4FinPr
import IGBlueprint.Lib.N14_4FinPrTwo

/-!
# Node 14.4, clause (i), from node 14.1

`unique_ordered`: two ordered laws of `n + 2` paths are equal. `n14_4_i`: **clause (i) of 14.4**, for all charts, from the frozen
text of 14.1 as the only hypothesis.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_4FinPr

variable {k : ℝ}

/-- **Uniqueness**: delete the last path. -/
theorem unique_ordered (H : H141 k) (hk : ordinary k) : ∀ (n : ℕ) {w : Word}, w.legal →
    ∀ {μ ν : Measure (Fin (n+2) → Curve)}, OrderedLaw k w μ → OrderedLaw k w ν → μ = ν
  | 0, w, hw, μ, ν, hμ, hν => by
    have h := (H w hw _ _ _ _ N17_2Close.stripChart_id).1.unique (in_id ((orderedLaw_two_iff k w μ).1 hμ))
      (in_id ((orderedLaw_two_iff k w ν).1 hν))
    have h' := congrArg (Measure.map e2.symm) h
    simpa only [MeasurableEquiv.map_symm_map] using h'
  | n+1, w, hw, μ, ν, hμ, hν => by
    have hM : ∀ v : Word, v.legal → ∀ U f, StripChart f U (pt 0) pole →
        ∀ ν, BichordIn f k v ν → ν.map Prod.fst = chordIn f k (v.more 0 2) := fun v hv U f hf ν hν =>
      ((H v hv U _ _ f hf).2 ν hν).1
    exact orderedLaw_eq_of_init hμ hν (unique_ordered H hk n (legal_add_right_two hw)
      (orderedLaw_init hk.1 hw hM hμ) (orderedLaw_init hk.1 hw hM hν))

/-- The paths of an ordered stack are chords. -/
theorem chords_of {n : ℕ} {w : Word} {ν : Measure (Fin (n+2) → Curve)} (h : OrderedLaw k w ν) (i : Fin (n+2)) :
    ∀ᵐ a ∂ν, halfChord (a i) := by
  filter_upwards [h.2.1] with a ha
  cases i using Fin.lastCases with
  | last => exact (ha (Fin.castSucc 0) (Fin.last (n+1)) (Fin.castSucc_lt_last _)).1.2.1
  | cast j => exact (ha j.castSucc (Fin.last (n+1)) (Fin.castSucc_lt_last _)).1.1

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem measurableSet_in : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
  (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end

/-- **Clause (i) of node 14.4**, from node 14.1. -/
theorem n14_4_i
    (H : ∀ (k : ℝ) (_ : ordinary k) (w : Word) (_ : w.legal) (U : Region) (a b : Sph) (f : SphereMap) (_ : StripChart f U a b),
      (∃! μ, BichordIn f k w μ) ∧
      ∀ μ, BichordIn f k w μ →
        μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
        μ.map Prod.snd = chordIn f k (w.more 2 0))
    (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨ν, hν⟩ := exists_ordered (H k hk) hk m hw
  have hm : AEMeasurable (fun (a : Fin (m+2) → Curve) i => (a i).map f) ν := by
    refine AEMeasurable.of_eval fun i => ?_
    have h1 : ∀ᵐ c ∂ν.map (fun a : Fin (m+2) → Curve => a i), c.trace ⊆ closure half :=
      (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_in).2
        ((chords_of hν i).mono fun a ha => ha.2.2)
    exact (N17_2Chart.aemeasurable_map isCompact_K hf.1.1.2 h1).comp_measurable (measurable_pi_apply i)
  refine ⟨_, ⟨ν, hν, hm, rfl⟩, ?_⟩
  rintro μ ⟨ν', hν', hl⟩
  rw [← hl.2, unique_ordered (H k hk) hk m hw hν' hν]

end IGBlueprint.Lib.N14_4FinEx
